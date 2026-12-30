// The game's own download (Trunk calls this as it fetches and starts it); the bar is pack.js's.
export default function () {
  return {
    onStart() {},
    onProgress({ current, total }) { window.loadingGame(current, total); },
    onComplete() { window.loadingStage("Starting…"); },
    onSuccess() {},
    onFailure(error) { window.trouble("The game couldn't start", String(error?.message ?? error)); },
  };
}
