// The Agda editor page: the core compiled from Agda, the view, and the
// playground's checker worker for diagnostics and semantic tokens.
import "../editor.css";
import { decodeTokens } from "@ag2o/brand/code_html";
import { semanticColors } from "@ag2o/brand/code_palette";
import { connectChecker, type CheckState, type Diagnostic } from "@ag2o/playground/checker";
import { agdaLanguage } from "@ag2o/playground/agda_language";
import { initial } from "@ag2o/playground/examples";
import { Doc } from "./core";
import type { Token } from "./lexer";
import { EditorView, wrapLimit, type Mark } from "./view";

function element<T extends HTMLElement>(selector: string) {
  const found = document.querySelector<T>(selector);
  if (!found) throw new Error(`Missing editor element ${selector}`);
  return found;
}

// One highlight per token type, coloured like the playground.
const style = document.createElement("style");
style.textContent = Object.entries(semanticColors)
  .map(([type, color]) => `::highlight(agx-${type}) { color: ${color}; }`)
  .join("\n");
document.head.append(style);

// Names the checker found in the document, for completion.
let names: string[] = [];
const keywords = new Set(agdaLanguage.keywords as string[]);

type ServerPosition = { line: number; character: number };
type ServerLocation = {
  uri?: string;
  targetUri?: string;
  range?: { start: ServerPosition };
  targetSelectionRange?: { start: ServerPosition };
};

// The module the checker sees. While a builtin module is shown, the view
// holds that read-only document instead, and the checker keeps this one.
let mainDoc = Doc.open(initial.source);
let mainRevision = 0;
let showingBuiltin = false;
let lastMarks: Mark[] = [];

function position(offset: number): ServerPosition {
  const line = view.doc.lineOf(offset);
  return { line, character: offset - view.doc.lineStart(line) };
}

const view = new EditorView(
  element("#editor"),
  mainDoc,
  (doc) => {
    if (showingBuiltin) return;
    mainDoc = doc;
    mainRevision++;
    checker.documentChanged();
  },
  {
    async hover(offset) {
      if (showingBuiltin) return undefined;
      const reply = await checker.navigate({
        method: "textDocument/hover",
        version: mainRevision,
        position: position(offset),
      });
      const hover = reply.result as { contents?: { value?: string } } | null;
      return reply.available ? hover?.contents?.value : undefined;
    },
    async definition(offset) {
      if (showingBuiltin) return undefined;
      const reply = await checker.navigate({
        method: "textDocument/definition",
        version: mainRevision,
        position: position(offset),
      });
      if (!reply.available || !reply.result) return undefined;
      const result = reply.result as ServerLocation | ServerLocation[];
      const location = Array.isArray(result) ? result[0] : result;
      const uri = location?.uri ?? location?.targetUri;
      const start = location?.targetSelectionRange?.start ?? location?.range?.start;
      if (!uri || !start) return undefined;
      if (uri.startsWith(`${builtinScheme}:`)) {
        await showBuiltin(uri, start);
        return undefined;
      }
      if (uri !== editorUri) return undefined;
      return offsetOf(start);
    },
    completions(prefix) {
      // Names of the document first, then keywords.
      const found = [...new Set(names.filter((name) => name.startsWith(prefix)))].sort();
      for (const keyword of [...keywords].sort()) {
        if (keyword.startsWith(prefix) && !found.includes(keyword)) found.push(keyword);
      }
      return found;
    },
  },
);
const panel = element("#diagnostics");
const statusLine = element("#check-status");

const editorUri = "agx-editor:///Main.agda";

// The legend of the language server's semantic tokens.
const tokenTypes = Object.keys(semanticColors);

const checker = connectChecker(
  new Worker(new URL("../playground/backend/worker.js", document.baseURI)),
  {
    uri: { toString: () => editorUri },
    getVersionId: () => mainRevision,
    getValue: () => mainDoc.text(),
  },
  (state) => show(state),
);

function offsetOf({ line, character }: Diagnostic["range"]["start"], doc = mainDoc) {
  if (line >= doc.lineCount) return doc.length;
  return Math.min(doc.lineStart(line) + character, doc.length);
}

function show(state: CheckState) {
  statusLine.textContent =
    state.kind === "checking" ? "Checking…" : state.kind === "failed" ? state.message : "Checked";
  if (state.kind === "checking") return;
  if (state.kind === "checked") names = state.symbols.map((symbol) => symbol.name);
  const diagnostics = state.kind === "checked" ? state.diagnostics : [];
  const marks: Mark[] = diagnostics.map((diagnostic) => ({
    from: offsetOf(diagnostic.range.start),
    to: offsetOf(diagnostic.range.end),
    severity: diagnostic.severity === 1 ? "error" : "warning",
    message: diagnostic.message,
  }));
  lastMarks = marks;
  if (!showingBuiltin) view.showMarks(marks);
  panel.replaceChildren(
    ...diagnostics.map((diagnostic) => {
      const item = document.createElement("li");
      item.className = diagnostic.severity === 1 ? "error" : "warning";
      item.textContent = `${diagnostic.range.start.line + 1}:${diagnostic.range.start.character + 1} ${diagnostic.message}`;
      return item;
    }),
  );
  if (diagnostics.length === 0) {
    const item = document.createElement("li");
    item.textContent = state.kind === "checked" ? "No problems." : "";
    panel.append(item);
  }
  if (state.kind === "checked") void requestTokens(mainRevision);
}

async function requestTokens(version: number) {
  const reply = await checker.navigate({ method: "textDocument/semanticTokens/full", version });
  const data = (reply.result as { data?: number[] } | null)?.data;
  if (!reply.available || !Array.isArray(data)) return;
  const lines = new Map<number, Token[]>();
  for (const { line, start, length, type } of decodeTokens(data, tokenTypes)) {
    if (!type) continue;
    let tokens = lines.get(line);
    if (!tokens) lines.set(line, (tokens = []));
    tokens.push({ start, length, type });
  }
  if (version === mainRevision && !showingBuiltin) {
    view.showSemanticTokens({ version: view.revision, lines });
  }
}

// Large inputs for trying the editor at scale.
function synthetic(lines: number, line: string) {
  return line.repeat(lines);
}
function open(doc: Doc) {
  leaveBuiltin(false);
  view.open(doc);
  mainDoc = doc;
  mainRevision++;
  checker.documentChanged();
}

// Builtin modules are documents the language server serves read-only.
const builtinScheme = "agx-builtin";
const banner = element("#builtin-banner");
const bannerName = element("#builtin-name");

async function showBuiltin(uri: string, start: ServerPosition) {
  const reply = await checker.navigate({ method: "agx/virtualDocument", params: { uri } });
  const text = (reply.result as { text?: unknown } | null)?.text;
  if (!reply.available || typeof text !== "string") return;
  showingBuiltin = true;
  view.readOnly = true;
  view.open(Doc.open(text));
  const target = offsetOf(start, view.doc);
  view.apply(view.doc.select([{ anchor: target, head: target }]));
  view.scrollToLine(Math.max(0, start.line - 5));
  bannerName.textContent = `${decodeURIComponent(uri.replace(/^agx-builtin:\/*/, ""))} (read-only)`;
  banner.hidden = false;
  view.focus();
}

function leaveBuiltin(restore: boolean) {
  if (!showingBuiltin) return;
  showingBuiltin = false;
  view.readOnly = false;
  banner.hidden = true;
  if (!restore) return;
  view.open(mainDoc);
  view.showMarks(lastMarks);
  void requestTokens(mainRevision);
  view.focus();
}
element<HTMLButtonElement>("#builtin-back").addEventListener("click", () => leaveBuiltin(true));
element<HTMLButtonElement>("#open-example").addEventListener("click", () =>
  open(Doc.open(initial.source)),
);
element<HTMLButtonElement>("#open-large").addEventListener("click", () =>
  open(
    Doc.open(synthetic(163_935, "  foo : ∀ {A : Set} → List A → ℕ -- a line of Agda-like text\n")),
  ),
);
element<HTMLButtonElement>("#open-lines").addEventListener("click", () =>
  open(Doc.open(synthetic(1_000_000, "x\n"))),
);
const wrapButton = element<HTMLButtonElement>("#toggle-wrap");
wrapButton.addEventListener("click", () => {
  const on = !view.wrapping;
  if (!view.setWrap(on)) {
    statusLine.textContent = `Wrapping is off above ${wrapLimit.toLocaleString("en")} lines.`;
    return;
  }
  wrapButton.setAttribute("aria-pressed", String(on));
  view.focus();
});
element("#input-kind").textContent =
  view.input === "editcontext" ? "Input: EditContext" : "Input: textarea fallback";

// Tests and the benchmark harness drive the editor through this handle.
(globalThis as { agdaEditor?: unknown }).agdaEditor = { view, Doc };
view.focus();
