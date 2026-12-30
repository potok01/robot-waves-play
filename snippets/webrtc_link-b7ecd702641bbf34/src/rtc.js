// WebRTC for the game: one Socket per hosted or joined game. Rust (lib.rs) polls `take` for what happened.
//
// The host opens a data channel straight to each guest. Nothing stands between them, not even to introduce them: the
// players do that, in whatever chat they have. The host sends a friend an invite, a link that says how to reach the
// host's browser; the friend's page makes a reply that says the same of theirs; the host pastes it, and they're
// connected. An invite is good for one friend. The dialogs for it are at the end.
//
// (All that's asked of anyone else is a STUN server's one question: what's my address, seen from outside?)

const READY = 0, OPEN = 1, PACKET = 2, CLOSED = 3, FAILED = 4;
const ICE_SERVERS = [{ urls: ["stun:stun.l.google.com:19302", "stun:stun.cloudflare.com:3478"] }];
// Finding our own addresses: how long till these will do. It takes longest while the game's still loading.
const GATHER = [[4_000, " typ srflx"], [12_000, "a=candidate:"], [30_000, ""]]; // seen from outside; any; none
const REPLY_TIMEOUT = 15 * 60_000;   // a guest waits this long for the host to paste their reply
const CONNECT_TIMEOUT = 3 * 60_000;  // the host tries this long after that (a phone in its chat app has its page asleep)
const REMIND_EVERY = 5_000;          // browsers give up on an address in 10 to 15 seconds; told it again, they go on
const MOST_INVITES = 8;              // out and unanswered: past that, the oldest stops working
const LOST_AFTER = 10_000;           // a link that stopped answering has this long to come back
const MAX_BUFFERED = 1 << 20;        // more than this waiting to go out: drop packets, as UDP would

// A timeout that doesn't count the time the page was too busy (starting the game) to hear anything.
const after = (ms, f) => {
  const timer = setInterval(() => { if ((ms -= 250) <= 0) { clearInterval(timer); f(); } }, 250);
  return timer; // (clearTimeout stops it too)
};

const sockets = new Map();
let nextSocket = 1;

// This browser's player number, kept between visits. A second tab playing at the same time gets its own.
let player;
function playerId() {
  return (player ??= (async () => {
    const asked = Number(new URLSearchParams(location.search).get("player"));
    if (Number.isSafeInteger(asked) && asked > 0) return asked;
    for (let slot = 0; ; slot++) {
      if (navigator.locks && slot < 32) {
        const free = await new Promise((done) => {
          navigator.locks.request(`player-${slot}`, { ifAvailable: true }, (lock) => {
            done(!!lock);
            return lock ? new Promise(() => {}) : undefined; // held until the tab closes
          }).catch(() => done(true));
        });
        if (!free) continue;
      }
      const fresh = () => {
        const [a, b] = crypto.getRandomValues(new Uint32Array(2));
        return (a & 0xfffff) * 2 ** 32 + b + 1;
      };
      try {
        const key = `player-id-${slot}`;
        const kept = Number(localStorage.getItem(key));
        if (Number.isSafeInteger(kept) && kept > 0) return kept;
        const id = fresh();
        localStorage.setItem(key, String(id));
        return id;
      } catch {
        return fresh(); // storage is off
      }
    }
  })());
}
if (typeof document !== "undefined") playerId(); // (not in a web worker the game may run)

// What players send each other. WebRTC describes how to reach a browser in a kilobyte of text, nearly all of it the
// same every time: a code is the rest, in letters and digits alone, which no chat app changes.
const INVITE = 1, REPLY = 2;
const LETTERS = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz";
const LONGEST_CODE = 2000, MOST_ADDRESSES = 8;
const NOT_A_CODE = "That isn't a whole code. Copy it again.";

const hash = (bytes) => bytes.reduce((h, b) => Math.imul(h ^ b, 0x01000193) >>> 0, 0x811c9dc5);
const hashText = (text) => hash([...new TextEncoder().encode(text)]);
const number = (n, size) => Array.from({ length: size }, (_, i) => Math.floor(n / 2 ** (8 * (size - 1 - i))) % 256);
const numberFrom = (bytes) => bytes.reduce((n, b) => n * 256 + b, 0);
const hex = (bytes) => bytes.map((b) => b.toString(16).padStart(2, "0")).join("");
const fromHex = (text) => text.match(/../g).map((b) => parseInt(b, 16));

// [kind, bytes] of an address (kind 0: IPv4, 1: IPv6, 2: a browser's stand-in for one on its own network).
function readHost(host) {
  const hidden = host.match(/^([0-9a-f]{8}(-[0-9a-f]{4}){3}-[0-9a-f]{12})\.local$/i);
  if (hidden) return [2, fromHex(hidden[1].replaceAll("-", ""))];
  if (/^\d+(\.\d+){3}$/.test(host)) {
    const ip = host.split(".").map(Number);
    return ip[0] === 127 || ip[0] === 0 || (ip[0] === 169 && ip[1] === 254) ? undefined : [0, ip];
  }
  if (!/^[0-9a-f:]+$/i.test(host)) return undefined;
  const [start, end] = host.split("::").map((part) => (part ? part.split(":") : []));
  const groups = end ? [...start, ...Array(8 - start.length - end.length).fill("0"), ...end] : start;
  const ip = groups.flatMap((g) => number(parseInt(g, 16), 2));
  const useless = (ip[0] === 0xfe && (ip[1] & 0xc0) === 0x80) || ip.slice(0, 15).every((b) => !b);
  return ip.length === 16 && !useless ? [1, ip] : undefined;
}
function writeHost(kind, bytes) {
  if (kind === 0) return bytes.join(".");
  const h = hex(bytes);
  if (kind === 1) return h.match(/..../g).join(":");
  return `${h.slice(0, 8)}-${h.slice(8, 12)}-${h.slice(12, 16)}-${h.slice(16, 20)}-${h.slice(20)}.local`;
}

const ORIGINS = ["host", "srflx", "relay"];

// `code`: { kind, game, version, id, player }, and `sdp`, the browser's description of itself.
function writeCode({ kind, game, version, id, player, sdp }) {
  const line = (start) => sdp.split("\r\n").find((l) => l.startsWith(start))?.slice(start.length);
  const text = (t) => [t.length, ...new TextEncoder().encode(t)];
  const addresses = new Map();
  for (const l of sdp.split("\r\n")) {
    const [, component, transport, , host, port, , type] = l.startsWith("a=candidate:") ? l.split(" ") : [];
    const origin = ORIGINS.indexOf(type), at = component === "1" && transport?.toLowerCase() === "udp" && origin >= 0 && readHost(host);
    if (at) addresses.set(`${host} ${port}`, [origin * 4 + at[0], ...number(Number(port), 2), ...at[1]]);
  }
  if (!addresses.size) throw new Error("no address to be reached at");
  // (the ones that work from anywhere first: they mustn't be the ones left out)
  const kept = [...addresses.values()].sort((a, b) => (b[0] >= 4) - (a[0] >= 4)).slice(0, MOST_ADDRESSES);
  const bytes = [
    kind, ...number(hashText(game), 2), ...number(hashText(version), 4), ...number(id, 4), ...number(player, 7),
    ...text(line("a=ice-ufrag:")), ...text(line("a=ice-pwd:")), ...fromHex(line("a=fingerprint:sha-256 ").replaceAll(":", "")),
    line("a=setup:") === "active" ? 1 : 0, ...kept.flat(),
  ];
  let n = BigInt(`0x${hex([...bytes, ...number(hash(bytes), 2)])}`), letters = "";
  for (; n; n /= 62n) letters = LETTERS[Number(n % 62n)] + letters;
  return letters;
}

// Reads a code, or a link with one in it. Throws what to tell the player.
function readCode(text, game, version) {
  const letters = text.split("join=").pop().replace(/\s/g, "");
  if (!letters || letters.length > LONGEST_CODE || /[^0-9A-Za-z]/.test(letters)) throw new Error(NOT_A_CODE);
  let n = 0n;
  for (const l of letters) n = n * 62n + BigInt(LETTERS.indexOf(l));
  const digits = n.toString(16), all = fromHex(digits.length % 2 ? `0${digits}` : digits);
  const bytes = all.slice(0, -2);
  if (all.length < 60 || numberFrom(all.slice(-2)) !== hash(bytes) % 65536) throw new Error(NOT_A_CODE);
  let at = 0;
  const take = (size) => {
    if (at + size > bytes.length) throw new Error(NOT_A_CODE);
    return bytes.slice(at, (at += size));
  };
  const [kind] = take(1);
  if (kind !== INVITE && kind !== REPLY) throw new Error(NOT_A_CODE);
  const itsGame = numberFrom(take(2)), itsVersion = numberFrom(take(4));
  if (game !== undefined && itsGame !== hashText(game) % 65536) throw new Error("That code is for another game.");
  if (version !== undefined && itsVersion !== hashText(version)) throw new Error("Different versions. Both reload the page.");
  const id = numberFrom(take(4)), player = numberFrom(take(7));
  const secret = () => {
    const word = String.fromCharCode(...take(take(1)[0]));
    if (!/^[0-9A-Za-z+/]{4,}$/.test(word)) throw new Error(NOT_A_CODE); // (it goes into lines of text)
    return word;
  };
  const user = secret(), password = secret(), print = take(32), [active] = take(1);
  const candidates = [];
  while (at < bytes.length) {
    const [what] = take(1), port = numberFrom(take(2)), origin = what >> 2, type = what & 3;
    if (origin > 2 || type > 2) throw new Error(NOT_A_CODE);
    const where = writeHost(type, take([4, 16, 16][type])), i = candidates.length;
    const priority = [126, 100, 0][origin] * 2 ** 24 + (65535 - i) * 256 + 255;
    candidates.push(`candidate:${i} 1 udp ${priority} ${where} ${port} typ ${ORIGINS[origin]}${origin ? " raddr 0.0.0.0 rport 0" : ""}`);
  }
  const sdp = [
    "v=0", "o=- 1 2 IN IP4 127.0.0.1", "s=-", "t=0 0", "a=group:BUNDLE 0",
    "m=application 9 UDP/DTLS/SCTP webrtc-datachannel", "c=IN IP4 0.0.0.0",
    `a=ice-ufrag:${user}`, `a=ice-pwd:${password}`, "a=ice-options:trickle",
    `a=fingerprint:sha-256 ${hex(print).toUpperCase().match(/../g).join(":")}`,
    `a=setup:${kind === INVITE ? "actpass" : active ? "active" : "passive"}`,
    "a=mid:0", "a=sctp-port:5000", "a=max-message-size:262144", "",
  ].join("\r\n");
  return { kind, id, player, sdp, candidates };
}

class Socket {
  constructor(hosting, game, version, code) {
    Object.assign(this, { hosting, game, version, code, closed: false });
    this.events = [];
    this.peers = new Map();   // our number -> { pc, dc, id, playerId, out, theirs, open, timer }
    this.nextPeer = 1;
    this.start().catch((e) => this.fail(e.message));
  }

  async start() {
    this.me = await playerId();
    if (this.closed) return;
    if (this.hosting) {
      this.code = nameFor(crypto.randomUUID());
      await this.prepare();
      this.events.push([READY, 0, this.code]);
      return;
    }
    const text = invites(this.code);
    if (!text) throw new Error("That invite is gone. Open the link again.");
    const invite = readCode(text, this.game, this.version);
    if (invite.kind !== INVITE) throw new Error("That's a reply. The host pastes it.");
    if (usedUp(this.code)) throw new Error("That invite was used. Ask for a new link.");
    const [, p] = this.add(invite.id, this.me);
    // (first without the host's addresses: a browser that gets through to them stops looking for its own, and the
    // reply would lack some)
    await p.pc.setRemoteDescription({ type: "offer", sdp: invite.sdp });
    const reply = await this.describe(p, REPLY);
    if (this.closed) return;
    this.reach(p, invite.candidates);
    this.timer = after(REPLY_TIMEOUT, () => this.fail("Your friend didn't paste your reply."));
    showReply(this, reply);
  }

  // Has an invite ready for the next friend.
  async prepare() {
    this.spare = undefined;
    this.making = true;
    refreshInvite(this);
    const [peer, p] = this.add(crypto.getRandomValues(new Uint32Array(1))[0]);
    try {
      const code = await this.describe(p, INVITE);
      if (this.closed) return;
      p.link = `${location.origin}${location.pathname}#join=${code}`;
      this.spare = p;
    } catch (e) {
      this.drop(peer);
      throw e;
    } finally {
      this.making = false;
      refreshInvite(this);
    }
  }

  // The link for the next friend, which is theirs from now on.
  handOut() {
    const p = this.spare;
    p.out = true;
    const out = [...this.peers].filter(([, q]) => q.out && !q.theirs);
    for (const [peer] of out.slice(0, -MOST_INVITES)) this.drop(peer);
    this.prepare().catch((e) => console.warn("webrtc: no next invite:", e));
    return p.link;
  }

  // What a friend sent back. Throws what's wrong with it.
  accept(text) {
    const reply = readCode(text, this.game, this.version);
    if (reply.kind !== REPLY) throw new Error("That's an invite. Paste the reply your friend sends back.");
    const [peer, p] = [...this.peers].find(([, q]) => q.id === reply.id) ?? [];
    if (!p) throw new Error("That invite is over. Send them a new link.");
    if (p.theirs) return;
    p.playerId = reply.player;
    p.theirs = [];
    p.timer = after(CONNECT_TIMEOUT, () => {
      this.drop(peer);
      tellInvite(this, "Couldn't connect. Send them a new link.");
    });
    p.pc.setRemoteDescription({ type: "answer", sdp: reply.sdp }).then(() => this.reach(p, reply.candidates)).catch((e) => {
      console.warn("webrtc:", e);
      this.drop(peer);
      tellInvite(this, NOT_A_CODE);
    });
  }

  add(id, player) {
    const peer = this.nextPeer++;
    const pc = new RTCPeerConnection({ iceServers: ICE_SERVERS });
    const dc = pc.createDataChannel("game", { negotiated: true, id: 0, ordered: false, maxRetransmits: 0 });
    dc.binaryType = "arraybuffer";
    const p = { pc, dc, id, playerId: player, open: false, theirs: undefined };
    this.peers.set(peer, p);
    dc.onopen = () => {
      if (!this.peers.has(peer)) return;
      clearTimeout(p.timer);
      clearTimeout(this.timer);
      clearInterval(p.remind);
      // The same player again (their tab reloaded or crashed) takes their old link's place.
      for (const [other, q] of this.peers) {
        if (this.hosting && other !== peer && q.open && q.playerId === p.playerId) this.drop(other, "joined again");
      }
      p.open = true;
      this.events.push([OPEN, peer, p.playerId]);
      if (this.hosting) tellInvite(this, "Connected", true);
      else { useUp(this.code); close_dialog(this); }
    };
    dc.onmessage = (e) => { if (p.open) this.events.push([PACKET, peer, new Uint8Array(e.data)]); };
    dc.onclose = () => this.drop(peer, "left");
    pc.onconnectionstatechange = () => {
      if (!p.open) return; // (till then it only means the other side isn't there yet)
      clearTimeout(p.lost);
      if (pc.connectionState === "failed") this.drop(peer, "connection lost");
      if (pc.connectionState === "disconnected") p.lost = after(LOST_AFTER, () => this.drop(peer, "connection lost"));
    };
    return [peer, p];
  }

  // Our side, as a code.
  async describe(p, kind) {
    await p.pc.setLocalDescription();
    await new Promise((done) => {
      const enough = [];
      const check = () => {
        const { sdp } = p.pc.localDescription;
        if (p.pc.iceGatheringState === "complete" || enough.some((e) => sdp.includes(e))) done();
      };
      p.pc.onicegatheringstatechange = p.pc.onicecandidate = check;
      for (const [time, address] of GATHER) setTimeout(() => { enough.push(address); check(); }, time);
      check();
    });
    return writeCode({ kind, game: this.game, version: this.version, id: p.id, player: this.me, sdp: p.pc.localDescription.sdp });
  }

  // Tries these addresses of theirs till the link's up.
  reach(p, candidates) {
    p.theirs = candidates;
    const tell = () => {
      for (const candidate of candidates) p.pc.addIceCandidate({ candidate, sdpMid: "0", sdpMLineIndex: 0 }).catch(() => {});
    };
    tell();
    if (!p.open) p.remind = setInterval(tell, REMIND_EVERY);
  }

  drop(peer, reason) {
    const p = this.peers.get(peer);
    if (!p) return;
    this.peers.delete(peer);
    letGo(p);
    if (p.open) this.events.push([CLOSED, peer, reason]);
    else if (!this.hosting) this.fail("Couldn't connect to the host.");
  }

  fail(reason) {
    if (this.closed) return;
    this.close();
    this.events.push([FAILED, 0, reason]);
  }

  close() {
    this.closed = true;
    clearTimeout(this.timer);
    for (const p of this.peers.values()) letGo(p);
    this.peers.clear();
    close_dialog(this);
  }
}

function letGo(p) {
  clearTimeout(p.timer);
  clearTimeout(p.lost);
  clearInterval(p.remind);
  p.pc.close();
}

// Closing the tab tells the others at once, instead of leaving them to time out.
addEventListener("pagehide", () => { for (const s of sockets.values()) s.close(); });

export function open(hosting, game, version, code) {
  sockets.set(nextSocket, new Socket(hosting, game, version, code));
  return nextSocket++;
}
export function take(socket) {
  const s = sockets.get(socket);
  if (!s?.events.length) return undefined;
  const events = s.events;
  s.events = [];
  return events;
}
export function send(socket, peer, bytes) {
  const dc = sockets.get(socket)?.peers.get(peer)?.dc;
  if (dc?.readyState !== "open" || dc.bufferedAmount > MAX_BUFFERED) return;
  try { dc.send(bytes); } catch (e) { console.warn("webrtc: send:", e); }
}
export function drop(socket, peer) { sockets.get(socket)?.drop(peer, "closed"); }
export function close(socket) { sockets.get(socket)?.close(); sockets.delete(socket); }

// ---------------------------------------------------------------------------------------------------------------------
// Invites the page was given. The game calls one by a short name (`K7QXM9`), which only this tab knows; it lasts for as
// long as the tab does, as the page may load again to join.

const NAMES = "0123456789ABCDEFGHJKMNPQRSTVWXYZ";
const nameFor = (text) => { const n = hashText(text); return Array.from({ length: 6 }, (_, i) => NAMES[(n >>> (5 * i)) & 31]).join(""); };
const kept = new Map();
function invites(name) {
  try { return kept.get(name) ?? sessionStorage.getItem(`invite:${name}`) ?? undefined; } catch { return undefined; }
}
function remember(text) {
  const invite = text.split("join=").pop().replace(/\s/g, ""), name = nameFor(invite);
  kept.set(name, invite);
  try { sessionStorage.setItem(`invite:${name}`, invite); } catch {}
  return name;
}
const used = new Set();
function useUp(name) { used.add(name); try { sessionStorage.setItem(`used:${name}`, "1"); } catch {} }
function usedUp(name) { try { return used.has(name) || sessionStorage.getItem(`used:${name}`) !== null; } catch { return false; } }

// The name for an invite somebody pasted (or that name, typed). Empty if it isn't one.
export function code_in(text) {
  const name = text.trim().toUpperCase();
  if (invites(name)) return name;
  let id;
  try { ({ id } = readCode(text)); } catch { return ""; }
  const ours = [...sockets.values()].find((s) => s.hosting && [...s.peers.values()].some((p) => p.id === id));
  if (ours) return ours.code;
  return remember(text);
}

// An invite link: `#join=...` (what's after a # stays in the browser). Taken off the address, so that loading the page
// again doesn't join again.
let arrived;
if (typeof document !== "undefined") {
  if (location.hash.includes("join=")) {
    arrived = remember(location.hash);
    history.replaceState(null, "", location.pathname + location.search);
  }
  // (another link, opened over this page)
  addEventListener("hashchange", () => {
    if (!location.hash.includes("join=")) return;
    if (location.search) location.replace(location.pathname + location.hash);
    else location.reload();
  });
}

export function query() {
  return arrived ? `?join=${arrived}${location.search.replace("?", "&")}` : location.search;
}

// ---------------------------------------------------------------------------------------------------------------------
// The dialogs.

const STYLE = `
.friends { box-sizing: border-box; width: min(430px, calc(100vw - 24px)); max-height: calc(100dvh - 24px); padding: 20px; overflow: auto;
  border: 1px solid #ffffff2e; border-radius: 16px; background: #182029; color: #f3f6f8; font: 16px/1.4 system-ui, sans-serif;
  touch-action: auto; user-select: text; box-shadow: 0 18px 60px #000a; }
.friends::backdrop { background: #0009; }
.friends h2 { margin: 0 0 14px; font-size: 21px; }
.friends p { margin: 0 0 8px; }
.friends .line { display: flex; gap: 8px; margin: 0 0 16px; }
.friends input { flex: 1; min-width: 0; padding: 0 12px; border: 1px solid #ffffff3d; border-radius: 10px; background: #0b1015; color: inherit; font: inherit; }
.friends button { min-width: 116px; min-height: 44px; padding: 0 14px; border: 0; border-radius: 10px; background: #34414e; color: inherit; font: 600 16px system-ui, sans-serif; cursor: pointer; }
.friends button.main { background: #ffc94d; color: #241a00; }
.friends button:disabled { opacity: .5; cursor: default; }
.friends :focus-visible { outline: 2px solid #8fd0ff; outline-offset: 2px; }
.friends .foot { display: flex; align-items: center; justify-content: space-between; gap: 12px; }
.friends .said { flex: 1; min-height: 44px; display: flex; align-items: center; color: #b9c7d2; }`;

let shown; // { socket, dialog, said, ... }: the one dialog that's up

function make(tag, props, ...inside) {
  const e = Object.assign(document.createElement(tag), props);
  e.append(...inside);
  return e;
}
function show(socket, title, parts, button, leave) {
  close_dialog();
  if (!document.getElementById("friends-style")) document.head.append(make("style", { id: "friends-style", textContent: STYLE }));
  const said = make("div", { className: "said", role: "status" });
  const foot = make("div", { className: "foot" }, said, make("button", { type: "button", textContent: button, onclick: leave }));
  const dialog = make("dialog", { className: "friends" }, make("h2", { textContent: title }), ...parts, foot);
  dialog.setAttribute("aria-label", title);
  // (what's typed and pressed here isn't for the game)
  for (const type of ["keydown", "keyup", "pointerdown", "pointerup", "wheel", "contextmenu", "touchstart", "touchend"]) dialog.addEventListener(type, (e) => e.stopPropagation());
  dialog.addEventListener("cancel", (e) => { e.preventDefault(); if (socket.hosting) leave(); });
  document.exitPointerLock?.();
  document.body.append(dialog);
  dialog.showModal();
  shown = { socket, dialog, said };
  return shown;
}
function close_dialog(socket = shown?.socket) {
  if (!shown || shown.socket !== socket) return;
  clearTimeout(shown.closing);
  shown.dialog.remove();
  shown = undefined;
  document.getElementById("game")?.focus();
}
// Copies what's in the box; if the browser won't, it's selected to copy by hand.
async function copyBox(box, said, done) {
  try {
    await navigator.clipboard.writeText(box.value);
    said.textContent = done;
  } catch {
    box.focus();
    box.select();
    said.textContent = "Copy the text in the box.";
  }
}

// The host's: opens over the game when it asks for it.
export function invite(code) {
  const socket = [...sockets.values()].find((s) => s.hosting && !s.closed && s.code === code);
  if (!socket || shown) return !!socket;
  const link = make("input", { readOnly: true, value: "", placeholder: "One link for each friend", ariaLabel: "Invite link" });
  const copy = make("button", { type: "button", className: "main" });
  const reply = make("input", { placeholder: "Their reply", ariaLabel: "Their reply", autocomplete: "off", spellcheck: false });
  const paste = make("button", { type: "button", textContent: "Paste" });
  const { said } = Object.assign(show(socket, "Invite a friend", [
    make("p", { textContent: "1. Send your friend a link" }), make("div", { className: "line" }, link, copy),
    make("p", { textContent: "2. Paste the reply they send back" }), make("div", { className: "line" }, reply, paste),
  ], "Close", () => close_dialog()), { copy });
  copy.onclick = () => {
    if (!socket.spare) return void socket.prepare().catch((e) => { said.textContent = e.message; });
    link.value = socket.handOut();
    copyBox(link, said, "Copied. Now send it.");
  };
  reply.oninput = () => {
    if (!reply.value.trim()) return;
    try { reading(socket, reply.value); reply.value = ""; } catch (e) { said.textContent = e.message; }
  };
  paste.onclick = async () => {
    try { reply.value = await navigator.clipboard.readText(); } catch { reply.focus(); said.textContent = "Paste it in the box."; return; }
    if (reply.value.trim()) reply.oninput(); else said.textContent = "Nothing copied yet.";
  };
  refreshInvite(socket);
  copy.focus();
  return true;
}
function reading(socket, text) {
  socket.accept(text);
  tellInvite(socket, "Connecting...");
}
function refreshInvite(socket) {
  if (shown?.socket !== socket || !shown.copy) return;
  shown.copy.disabled = socket.making;
  shown.copy.textContent = "Copy link";
}
function tellInvite(socket, words, done) {
  if (shown?.socket !== socket) return;
  shown.said.textContent = words;
  clearTimeout(shown.closing);
  if (done) shown.closing = setTimeout(() => close_dialog(socket), 1200);
}
// (a reply pasted with the dialog shut)
if (typeof document !== "undefined") addEventListener("paste", (e) => {
  const socket = [...sockets.values()].find((s) => s.hosting && !s.closed);
  if (!socket || shown) return;
  try {
    const text = e.clipboardData.getData("text");
    if (readCode(text, socket.game, socket.version).kind !== REPLY) return;
    invite(socket.code);
    reading(socket, text);
  } catch (e) { if (shown) shown.said.textContent = e.message; }
});

// The guest's: up from when the reply's ready till the host has pasted it.
function showReply(socket, reply) {
  const box = make("input", { readOnly: true, value: reply, ariaLabel: "Your reply" });
  const copy = make("button", { type: "button", className: "main", textContent: "Copy reply" });
  const { said } = show(socket, "Send your friend this reply", [
    make("p", { textContent: "They paste it to let you in. Keep this page open." }), make("div", { className: "line" }, box, copy),
  ], "Cancel", () => socket.fail("Joining canceled."));
  copy.onclick = () => copyBox(box, said, "Copied. Waiting for them...");
  copy.focus();
}

let clipboard;
export function ask_paste() {
  clipboard = undefined;
  const read = navigator.clipboard?.readText?.() ?? Promise.reject(new Error("can't be read here"));
  read.then((text) => { clipboard = text; }, (e) => { console.warn("clipboard:", e); clipboard = ""; });
}
export function pasted() { const text = clipboard; clipboard = undefined; return text; }
export function reload(search) { location.search = search; }

export function hidden() { return document.hidden || !!window.leaving; }
export function pipelines_waiting() { return window.pipelinesWaiting?.() ?? 0; }
export function ask(what, now) { return prompt(what, now) ?? undefined; }

export function touch() { return !!window.isTouch; }
export function touch_buttons(json) { window.setTouchButtons?.(JSON.parse(json)); }
export function finger() { return new Float32Array(window.askedFinger?.() ?? []); }
export function finger_on(slides, along, unit, x, y) { window.fingerOn?.(slides, along, unit, x, y); }

// Saves are the whole site's, and several games may share one (GitHub Pages): each folder there keeps its own.
const folder = location.pathname.replace(/[^/]*$/, "");
const PREFIX = folder === "/" ? "save:" : `save:${folder}:`;
export function store_get(key) { try { return localStorage.getItem(PREFIX + key) ?? undefined; } catch { return undefined; } }
export function store_set(key, value) { try { localStorage.setItem(PREFIX + key, value); return true; } catch { return false; } }
export function store_remove(key) { try { localStorage.removeItem(PREFIX + key); } catch {} }
export function store_keys() {
  try { return Object.keys(localStorage).filter((k) => k.startsWith(PREFIX)).map((k) => k.slice(PREFIX.length)); } catch { return []; }
}
