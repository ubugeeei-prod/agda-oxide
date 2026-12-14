// The benchmark page: the Agda editor or Monaco in the same frame, with the
// same font, line height and size, driven by .x/bench/editor/browser_bench.mjs.
import "../editor.css";
import * as monaco from "monaco-editor/editor/editor.api.js";
import EditorWorker from "monaco-editor/editor/editor.worker.js?worker";
import { registerAgda } from "../../playground/src/agda_language";
import { Doc } from "./core";
import { EditorView } from "./view";

type Bench = {
  open(text: string): void;
  /** Place one cursor at the start of each of the first n lines. */
  cursorsAtLineStarts(n: number): void;
  cursorAt(line: number): void;
  paste(text: string): void;
  scrollBy(pixels: number): void;
  focus(): void;
  text(): string;
};

const host = document.querySelector<HTMLElement>("#host");
if (!host) throw new Error("Missing benchmark host");
const which = new URLSearchParams(location.search).get("editor");
let bench: Bench;

if (which === "monaco") {
  globalThis.MonacoEnvironment = { getWorker: () => new EditorWorker() };
  registerAgda(monaco);
  const model = monaco.editor.createModel("", "agda");
  const editor = monaco.editor.create(host, {
    model,
    fontFamily: getComputedStyle(document.body).getPropertyValue("--font-code"),
    fontSize: 14,
    lineHeight: 22,
    minimap: { enabled: false },
    automaticLayout: true,
  });
  const scroll = () => editor.getScrollTop();
  bench = {
    open: (text) => model.setValue(text),
    cursorsAtLineStarts: (n) =>
      editor.setSelections(
        Array.from(
          { length: Math.min(n, model.getLineCount()) },
          (_, k) => new monaco.Selection(k + 1, 1, k + 1, 1),
        ),
      ),
    cursorAt: (line) => editor.setSelection(new monaco.Selection(line + 1, 1, line + 1, 1)),
    paste: (text) =>
      editor.executeEdits("bench", [
        { range: editor.getSelection() ?? new monaco.Range(1, 1, 1, 1), text },
      ]),
    scrollBy: (pixels) => editor.setScrollTop(scroll() + pixels),
    focus: () => editor.focus(),
    text: () => model.getValue(),
  };
} else {
  const view = new EditorView(host, Doc.open(""), () => {});
  bench = {
    open: (text) => view.open(Doc.open(text)),
    cursorsAtLineStarts: (n) => {
      const doc = view.doc;
      const count = Math.min(n, doc.lineCount);
      const starts = Array.from({ length: count }, (_, k) => doc.lineStart(k));
      view.apply(doc.select(starts.map((p) => ({ anchor: p, head: p }))));
    },
    cursorAt: (line) => {
      const p = view.doc.lineStart(line);
      view.apply(view.doc.select([{ anchor: p, head: p }]));
    },
    paste: (text) => view.apply(view.doc.type(text)),
    scrollBy: (pixels) => {
      view.scrollElement.scrollTop += pixels;
    },
    focus: () => view.focus(),
    text: () => view.doc.text(),
  };
}

(globalThis as { bench?: Bench }).bench = bench;
