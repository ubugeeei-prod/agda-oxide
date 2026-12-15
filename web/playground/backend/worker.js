// The checker sees the document as the file named after its module, as Agda
// requires; the page names the file and its own URI for the document. Replies
// report locations in the page's URI.
let uri;
let editorUri;
let receive;
let opened = false;
// The revision the server last checked, which its navigation index covers.
let checkedVersion;

function rpc(method, params, id) {
  return JSON.parse(receive(JSON.stringify({ jsonrpc: "2.0", id, method, params })));
}

// Locations in the checked file, renamed to the page's URI for the document.
function forEditor(result) {
  if (uri === undefined || editorUri === undefined) return result;
  const name = JSON.stringify(uri);
  return JSON.parse(JSON.stringify(result).split(name).join(JSON.stringify(editorUri)));
}

function documentSymbols() {
  try {
    const [reply] = rpc("textDocument/documentSymbol", { textDocument: { uri } }, 2);
    return Array.isArray(reply?.result) ? forEditor(reply.result) : [];
  } catch {
    return [];
  }
}

function close() {
  if (opened) rpc("textDocument/didClose", { textDocument: { uri } });
  opened = false;
  checkedVersion = undefined;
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
      result: forEditor(reply?.result ?? null),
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
  const { version, text, file } = data;
  editorUri = data.editorUri;
  // A renamed module is a different file: close the old one first.
  const fileUri = `file:///${file}`;
  if (fileUri !== uri) {
    try {
      close();
    } catch (closeError) {
      self.postMessage({ kind: "unavailable", message: closeError.message });
      return;
    }
    uri = fileUri;
  }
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
      file,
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
