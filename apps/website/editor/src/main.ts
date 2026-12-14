// The Agda editor page: the core compiled from Agda, the view, and the
// playground's checker worker for diagnostics and semantic tokens.
import "../editor.css";
import { connectChecker, type CheckState, type Diagnostic } from "../../playground/src/checker";
import { decodeTokens } from "../../playground/src/code_html";
import { initial } from "../../playground/src/examples";
import { semanticColors } from "../../playground/src/themes";
import { Doc } from "./core";
import type { Token } from "./lexer";
import { EditorView, type Mark } from "./view";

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

const view = new EditorView(element("#editor"), Doc.open(initial.source), () =>
  checker.documentChanged(),
);
const panel = element("#diagnostics");
const statusLine = element("#check-status");

// The legend of the language server's semantic tokens.
const tokenTypes = Object.keys(semanticColors);

const checker = connectChecker(
  new Worker(new URL("../playground/backend/worker.js", document.baseURI)),
  {
    uri: { toString: () => "agx-editor:///Main.agda" },
    getVersionId: () => view.revision,
    getValue: () => view.doc.text(),
  },
  (state) => show(state),
);

function offset({ line, character }: Diagnostic["range"]["start"]) {
  const doc = view.doc;
  if (line >= doc.lineCount) return doc.length;
  return Math.min(doc.lineStart(line) + character, doc.length);
}

function show(state: CheckState) {
  statusLine.textContent =
    state.kind === "checking" ? "Checking…" : state.kind === "failed" ? state.message : "Checked";
  if (state.kind === "checking") return;
  const diagnostics = state.kind === "checked" ? state.diagnostics : [];
  const marks: Mark[] = diagnostics.map((diagnostic) => ({
    from: offset(diagnostic.range.start),
    to: offset(diagnostic.range.end),
    severity: diagnostic.severity === 1 ? "error" : "warning",
    message: diagnostic.message,
  }));
  view.showMarks(marks);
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
  if (state.kind === "checked") void requestTokens(view.revision);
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
  view.showSemanticTokens({ version, lines });
}

// Large inputs for trying the editor at scale.
function synthetic(lines: number, line: string) {
  return line.repeat(lines);
}
function open(doc: Doc) {
  view.open(doc);
  checker.documentChanged();
}
element<HTMLButtonElement>("#open-example").addEventListener("click", () =>
  open(Doc.open(initial.source)),
);
element<HTMLButtonElement>("#open-large").addEventListener("click", () =>
  view.open(
    Doc.open(synthetic(163_935, "  foo : ∀ {A : Set} → List A → ℕ -- a line of Agda-like text\n")),
  ),
);
element<HTMLButtonElement>("#open-lines").addEventListener("click", () =>
  open(Doc.open(synthetic(1_000_000, "x\n"))),
);
element("#input-kind").textContent =
  view.input === "editcontext" ? "Input: EditContext" : "Input: textarea fallback";

// Tests and the benchmark harness drive the editor through this handle.
(globalThis as { agdaEditor?: unknown }).agdaEditor = { view, Doc };
view.focus();
