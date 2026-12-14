import "../playground.css";
import { connectChecker, type NavigationReply, type NavigationRequest } from "./checker";
import { renderDiagnostics } from "./diagnostics_view";
import { connectErrorSteps } from "./error_steps";
import { documentFile } from "./document_file";
import { createAgdaEditor } from "./editor";
import { examples, initial, type Example } from "./examples";
import { connectExamplesMenu } from "./examples_menu";
import { connectHelpDialog } from "./help_dialog";
import { connectInspectorTabs } from "./inspector_tabs";
import { connectInspectorSplitter } from "./inspector_splitter";
import { createOutline } from "./outline_view";
import { encodeShareFragment, readShareFragment, type ShareReading } from "./share_link";
import { createStatusReadout } from "./status_readout";

function element<T extends HTMLElement>(selector: string) {
  const found = document.querySelector<T>(selector);
  if (!found) throw new Error(`Missing playground element ${selector}`);
  return found;
}

// A share link in the fragment replaces the opening module before the
// editor and the checker start, so the first check is of the shared code.
const notice = element("#share-notice");
function tell(message: string) {
  notice.textContent = message;
  notice.hidden = false;
}
function opened(reading: ShareReading) {
  if (reading.kind === "invalid") tell(`${reading.reason} The default example is shown instead.`);
  if (reading.kind !== "document") return { example: initial, source: initial.source };
  const { source, example: id } = reading.document;
  const example = examples.find((candidate) => candidate.id === id && candidate.source === source);
  return { example, source };
}
const start = opened(await readShareFragment(location.hash));

const goBack = element<HTMLButtonElement>("#jump-back");
// The checker starts after the editor, which owns the model it checks.
let navigate: (request: NavigationRequest) => Promise<NavigationReply> = () =>
  Promise.resolve({ available: false, result: null });
const editor = createAgdaEditor(
  element("#editor"),
  element("#editor-overlays"),
  start.source,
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
    // An example chosen from the menu is no longer the shared document.
    history.replaceState(null, "", location.pathname + location.search);
    notice.hidden = true;
    open(example, example.source);
  },
);

let current: Example | undefined;
function show(example: Example | undefined) {
  current = example;
  title.textContent = example?.title ?? "Shared module";
  description.textContent = example?.description ?? "A module opened from a share link.";
  markCurrent(example);
}
function open(example: Example | undefined, text: string) {
  show(example);
  editor.updateOutline([]);
  editor.replaceSource(text);
}
show(start.example);

// Sharing puts the document in the fragment, so the link works on the static
// site with no server, and copies the link. The example is named only while
// its source is unchanged.
element("#share").addEventListener("click", async () => {
  const text = model.getValue();
  const example = current && current.source === text ? current.id : undefined;
  let fragment: string;
  try {
    fragment = await encodeShareFragment({ source: text, example });
  } catch {
    tell("This module is too large to share: a link carries at most 64 KiB.");
    return;
  }
  history.replaceState(null, "", `#${fragment}`);
  try {
    await navigator.clipboard.writeText(location.href);
    tell("Link copied to the clipboard.");
  } catch {
    tell("The link is in the address bar.");
  }
});
// A link pasted into the address bar of an open page also opens its code.
window.addEventListener("hashchange", async () => {
  const reading = await readShareFragment(location.hash);
  if (reading.kind === "none") return;
  const next = opened(reading);
  open(next.example, next.source);
});

// The running head and the title start at the code's first column, wherever
// the gutter ends: at every width, once the fonts load, and when the line
// numbers gain a digit.
const workbench = element("#workbench");
function alignHeading() {
  const inset = editor.codeEdge() - workbench.getBoundingClientRect().left;
  workbench.style.setProperty("--code-inset", `${inset}px`);
}
alignHeading();
editor.onLayout(alignHeading);
window.addEventListener("resize", alignHeading);
void document.fonts.ready.then(alignHeading);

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
  {
    tab: element<HTMLButtonElement>("#tab-outline"),
    section: outlinePanel,
    onSelect: outline.show,
  },
]);
connectHelpDialog({
  toggle: element<HTMLButtonElement>("#help-toggle"),
  dialog: element<HTMLDialogElement>("#help"),
  close: element<HTMLButtonElement>("#help-close"),
  filter: element<HTMLInputElement>("#abbreviation-filter"),
  abbreviations: element<HTMLDListElement>("#abbreviations"),
  empty: element("#abbreviations-empty"),
});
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
const updateErrorSteps = connectErrorSteps(
  {
    bar: element("#error-steps"),
    label: element("#error-position"),
    previous: element<HTMLButtonElement>("#previous-error"),
    next: element<HTMLButtonElement>("#next-error"),
  },
  ({ range }) => editor.reveal(range),
);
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
// The editor follows the inspector's width through its automatic layout, and
// the heading follows the editor.
connectInspectorSplitter({
  page: document.body,
  splitter: element("#splitter"),
  inspector: element("#inspector"),
  workspace: element(".workspace"),
  narrow,
});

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
  if (state.kind !== "checking") {
    updateErrorSteps(state.kind === "checked" ? state.diagnostics : []);
  }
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
