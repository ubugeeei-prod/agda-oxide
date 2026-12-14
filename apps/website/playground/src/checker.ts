import { documentFile } from "./document_file";

export type Diagnostic = {
  message: string;
  severity: number;
  range: {
    start: { line: number; character: number };
    end: { line: number; character: number };
  };
};

export type DocumentSymbol = {
  name: string;
  kind: number;
  location: { uri: string; range: Diagnostic["range"] };
};

export type CheckState =
  | { kind: "checking" }
  | {
      kind: "checked";
      /** The file the document was checked as, named after its module. */
      file: string;
      diagnostics: readonly Diagnostic[];
      symbols: readonly DocumentSymbol[];
    }
  | { kind: "failed"; message: string };

/** A position as the language server counts it: zero-based UTF-16 units. */
export type Position = { line: number; character: number };

export type NavigationRequest =
  | {
      method: "textDocument/hover" | "textDocument/definition";
      version: number;
      position: Position;
    }
  | { method: "textDocument/semanticTokens/full"; version: number }
  | { method: "agx/virtualDocument"; params: { uri: string } };

/** A reply from the checker's navigation index. `available` is false when the
 * checker has no index for the requested revision or could not answer. */
export type NavigationReply = { available: boolean; result: unknown };

type WorkerReply =
  | { kind: "ready" }
  | { kind: "navigation"; id: number; available: boolean; result: unknown }
  | {
      kind: "checked";
      version: number;
      file: string;
      diagnostics: Diagnostic[];
      symbols: DocumentSymbol[];
    }
  | { kind: "rejected"; version: number; message: string }
  | { kind: "unavailable"; message: string };

type Document = {
  /** The editor's name for the document. The worker reports locations in it. */
  readonly uri: { toString(): string };
  getVersionId(): number;
  getValue(): string;
};

export function connectChecker(
  worker: Worker,
  source: Document,
  render: (state: CheckState) => void,
) {
  let phase: "loading" | "ready" | "unavailable" = "loading";
  let timer: number | undefined;
  let inFlight: number | undefined;
  let lastSent: number | undefined;
  let nextRequest = 0;
  const pending = new Map<number, (reply: NavigationReply) => void>();

  function navigate(request: NavigationRequest): Promise<NavigationReply> {
    if (phase !== "ready") return Promise.resolve({ available: false, result: null });
    const id = nextRequest++;
    return new Promise((resolve) => {
      pending.set(id, resolve);
      worker.postMessage({ kind: "navigate", id, ...request });
    });
  }

  function checkLatest() {
    if (phase !== "ready" || timer !== undefined || inFlight !== undefined) return;
    const version = source.getVersionId();
    if (version === lastSent) return;
    lastSent = version;
    inFlight = version;
    render({ kind: "checking" });
    const text = source.getValue();
    worker.postMessage({
      version,
      text,
      file: documentFile(text),
      editorUri: source.uri.toString(),
    });
  }

  function unavailable(message: string) {
    if (phase === "unavailable") return;
    phase = "unavailable";
    inFlight = undefined;
    for (const resolve of pending.values()) resolve({ available: false, result: null });
    pending.clear();
    window.clearTimeout(timer);
    worker.terminate();
    render({ kind: "failed", message: `Checker unavailable. ${message}` });
  }

  worker.addEventListener("message", ({ data }: MessageEvent<WorkerReply>) => {
    if (data.kind === "unavailable") {
      unavailable(data.message);
      return;
    }
    if (data.kind === "navigation") {
      pending.get(data.id)?.({ available: data.available, result: data.result });
      pending.delete(data.id);
      return;
    }
    if (data.kind === "ready") {
      if (phase !== "loading") return;
      phase = "ready";
      checkLatest();
      return;
    }
    if (data.version !== inFlight) return;
    inFlight = undefined;
    if (data.version === source.getVersionId()) {
      render(
        data.kind === "checked"
          ? {
              kind: "checked",
              file: data.file,
              diagnostics: data.diagnostics,
              symbols: data.symbols,
            }
          : { kind: "failed", message: data.message },
      );
    }
    checkLatest();
  });
  worker.addEventListener("error", ({ message }) => unavailable(message));

  function documentChanged() {
    if (phase !== "ready") return;
    render({ kind: "checking" });
    window.clearTimeout(timer);
    timer = window.setTimeout(() => {
      timer = undefined;
      checkLatest();
    }, 150);
  }

  return { documentChanged, navigate };
}
