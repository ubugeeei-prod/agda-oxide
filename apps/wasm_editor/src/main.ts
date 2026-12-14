import "../playground.css";
import { connectChecker, type NavigationReply, type NavigationRequest } from "./checker";
import { renderDiagnostics } from "./diagnostics_view";
import { documentFile } from "./document_file";
import { createAgdaEditor } from "./editor";
import { examples, initial, type Example } from "./examples";
import { connectExamplesMenu } from "./examples_menu";
import { renderInputReference } from "./input_method_view";
import { connectInspectorTabs } from "./inspector_tabs";
import { createOutline } from "./outline_view";
import { createStatusReadout } from "./status_readout";

function element<T extends HTMLElement>(selector: string) {
  const found = document.querySelector<T>(selector);
  if (!found) throw new Error(`Missing playground element ${selector}`);
  return found;
}

const goBack = element<HTMLButtonElement>("#jump-back");
// The checker starts after the editor, which owns the model it checks.
let navigate: (request: NavigationRequest) => Promise<NavigationReply> = () =>
  Promise.resolve({ available: false, result: null });
const editor = createAgdaEditor(
  element("#editor"),
  element("#editor-overlays"),
  initial.source,
  (canGoBack) => {
    goBack.disabled = !canGoBack;
  },
  (request) => navigate(request),
);
const { model } = editor;

const title = element("#current-title");
const description = element("#sample-description");
const markCurrent = connectExamplesMenu(
  {
    workbench: element("#workbench"),
    toggle: element<HTMLButtonElement>("#example-toggle"),
    panel: element("#examples-panel"),
    filter: element<HTMLInputElement>("#examples-filter"),
    list: element("#examples-list"),
    empty: element("#examples-empty"),
  },
  examples,
  (example) => {
    show(example);
    editor.updateOutline([]);
    editor.replaceSource(example.source);
  },
);

function show(example: Example) {
  title.textContent = example.title;
  description.textContent = example.description;
  markCurrent(example);
}
show(initial);

const cursor = element("#cursor-position");
editor.onCursor((line, column) => {
  cursor.textContent = `Ln ${line}, Col ${column}`;
});

const outlinePanel = element("#outline-panel");
const outline = createOutline(
  outlinePanel,
  element<HTMLUListElement>("#outline"),
  element("#outline-note"),
  editor.reveal,
);
connectInspectorTabs(element("#inspector-body"), [
  { tab: element<HTMLButtonElement>("#tab-diagnostics"), section: element("#diagnostics-panel") },
  { tab: element<HTMLButtonElement>("#tab-input"), section: element("#input-panel") },
  {
    tab: element<HTMLButtonElement>("#tab-outline"),
    section: outlinePanel,
    onSelect: outline.show,
  },
]);
renderInputReference(element<HTMLDListElement>("#abbreviations"));
element("#show-diagnostics").addEventListener("click", () => {
  const tab = element<HTMLButtonElement>("#tab-diagnostics");
  tab.click();
  tab.focus();
  tab.scrollIntoView({ block: "nearest" });
});
for (const button of element("#symbol-keys").querySelectorAll("button")) {
  button.addEventListener("click", () => editor.insertSymbol(button.textContent.trim()));
}
for (const button of element("#editor-actions").querySelectorAll<HTMLButtonElement>(
  "button[data-action]",
)) {
  button.addEventListener("click", () => {
    const action = button.dataset.action;
    if (action) void editor.runAction(action);
  });
}
element("#jump-to-declaration").addEventListener("click", () => void editor.jumpToDeclaration());
goBack.addEventListener("click", editor.goBack);

const panel = {
  panel: element("#diagnostics-panel"),
  list: element<HTMLUListElement>("#diagnostics"),
  note: element("#diagnostics-note"),
  count: element("#diagnostics-count"),
};
const source = { lineAt: (line: number) => model.getLineContent(line + 1) };
const readoutElement = element(".readout");
const readout = createStatusReadout(readoutElement, element("#status-text"), element("#elapsed"));
const narrow = window.matchMedia("(max-width: 820px)");
const mobileControls = element("#mobile-check-tools");
const statusbar = element("#statusbar");
function placeReadout() {
  (narrow.matches ? mobileControls : statusbar).prepend(readoutElement);
}
placeReadout();
narrow.addEventListener("change", placeReadout);

// The worker and its Wasm assets sit beside the playground page.
const workerUrl = new URL("backend/worker.js", document.baseURI);
const documentKind = element(".document-kind");
documentKind.textContent = documentFile(model.getValue());
const checker = connectChecker(new Worker(workerUrl), model, (state) => {
  readout(state);
  if (state.kind === "checked") documentKind.textContent = state.file;
  outline.update(state);
  if (state.kind !== "checking") {
    editor.showMarkers(state.kind === "checked" ? state.diagnostics : []);
    editor.updateOutline(state.kind === "checked" ? state.symbols : []);
  }
  renderDiagnostics(panel, state, source, ({ range }) => editor.reveal(range));
});
model.onDidChangeContent(checker.documentChanged);
navigate = checker.navigate;

const commit = import.meta.env.AGX_COMMIT;
if (commit) {
  const link = element<HTMLAnchorElement>("#build-commit");
  link.href = `https://github.com/ubugeeei-prod/agda-oxide/commit/${commit}`;
  link.textContent = commit.slice(0, 7);
  element("#build").hidden = false;
}
