const uri = "file:///Example.agda";
let receive;
let opened = false;
// The revision the server last checked, which its navigation index covers.
let checkedVersion;

function rpc(method, params, id) {
  return JSON.parse(receive(JSON.stringify({ jsonrpc: "2.0", id, method, params })));
}

function documentSymbols() {
  try {
    const [reply] = rpc("textDocument/documentSymbol", { textDocument: { uri } }, 2);
    return Array.isArray(reply?.result) ? reply.result : [];
  } catch {
    return [];
  }
}

Object.defineProperty(self, "agxReceive", {
  set(handler) {
    receive = handler;
    queueMicrotask(() => {
      const [reply] = rpc("initialize", { capabilities: {} }, 1);
      if (reply?.result?.capabilities?.positionEncoding !== "utf-16") {
        throw new Error(reply?.error?.message ?? "Could not initialize agx");
      }
      rpc("initialized", {});
      self.postMessage({ kind: "ready" });
    });
  },
});

// Hover, go to definition, and builtin documents read the checker's index of
// the revision the page names. Another revision has no index here.
function navigate({ id, method, version, position, params }) {
  if (version !== undefined && version !== checkedVersion) {
    self.postMessage({ kind: "navigation", id, available: false, result: null });
    return;
  }
  try {
    const [reply] = rpc(method, params ?? { textDocument: { uri }, position }, `navigation-${id}`);
    self.postMessage({
      kind: "navigation",
      id,
      available: !reply?.error,
      result: reply?.result ?? null,
    });
  } catch {
    self.postMessage({ kind: "navigation", id, available: false, result: null });
  }
}

self.addEventListener("message", ({ data }) => {
  if (data.kind === "navigate") {
    navigate(data);
    return;
  }
  const { version, text } = data;
  const textDocument = { uri, version };
  try {
    const messages = opened
      ? rpc("textDocument/didChange", { textDocument, contentChanges: [{ text }] })
      : rpc("textDocument/didOpen", {
          textDocument: { ...textDocument, languageId: "agda", text },
        });
    const publication = messages.find(
      ({ method, params }) =>
        method === "textDocument/publishDiagnostics" &&
        params.uri === uri &&
        params.version === version,
    );
    if (!publication) {
      const failure = messages.find(({ method }) => method === "window/logMessage");
      throw new Error(failure?.params.message ?? "agx did not check this revision");
    }
    opened = true;
    checkedVersion = version;
    self.postMessage({
      kind: "checked",
      version,
      diagnostics: publication.params.diagnostics,
      symbols: documentSymbols(),
    });
  } catch (error) {
    opened = false;
    checkedVersion = undefined;
    // A rejected newer LSP revision must be closed before the next open.
    try {
      rpc("textDocument/didClose", { textDocument: { uri } });
      self.postMessage({ kind: "rejected", version, message: error.message });
    } catch (closeError) {
      self.postMessage({ kind: "unavailable", message: closeError.message });
    }
  }
});

self.addEventListener("unhandledrejection", ({ reason }) => {
  self.postMessage({ kind: "unavailable", message: reason?.message ?? String(reason) });
});

importScripts("./agx_worker.bc.wasm.js");
