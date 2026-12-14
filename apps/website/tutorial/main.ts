import "./tutorial.css";
import {
  connectChecker,
  type CheckState,
  type NavigationReply,
  type NavigationRequest,
} from "../playground/src/checker";
import { addCopyButtons } from "../playground/src/code_copy";
import { createAgdaEditor } from "../playground/src/editor";
import fillReadings from "./fill_readings.agda?raw";
import firstFilled from "./first_filled.agda?raw";
import firstReading from "./first_reading.agda?raw";
import remaining from "./remaining.agda?raw";

const lessons = [
  { id: "patterns", starter: remaining.replace("decrement zero = zero\n", "") },
  { id: "nonempty", starter: firstReading.replace("first (cons 12 nil)", "first nil") },
  { id: "length", starter: fillReadings.replace("= cons value (fill n value)", "= fill n value") },
  { id: "equality", starter: firstFilled.replace("≡ value", "≡ suc value") },
] as const;

function element<T extends HTMLElement>(selector: string) {
  const found = document.querySelector<T>(selector);
  if (!found) throw new Error(`Missing tutorial element ${selector}`);
  return found;
}

const indexInUrl = () =>
  Math.max(
    0,
    lessons.findIndex(({ id }) => location.hash === `#${id}`),
  );
const drafts = new Map<string, string>();
let current = indexInUrl();

const back = element<HTMLButtonElement>("#editor-back");
let navigate: (request: NavigationRequest) => Promise<NavigationReply> = () =>
  Promise.resolve({ available: false, result: null });
const editor = createAgdaEditor(
  element("#editor"),
  element("#editor-overlays"),
  lessons[current].starter,
  (canGoBack) => {
    back.disabled = !canGoBack;
  },
  (request) => navigate(request),
  { ariaLabel: "Agda ソースコード", wrap: true },
);
back.addEventListener("click", editor.goBack);

const status = element("#check-status");
const diagnosticsPanel = element("#diagnostics-panel");
const diagnostics = element<HTMLUListElement>("#diagnostics");
const statusText = {
  checking: "チェック中…",
  failed: "型チェックを完了できませんでした",
  error: "型エラーがあります",
  notes: "型チェック成功（診断あり）",
  checked: "型チェック成功",
};

function render(state: CheckState) {
  const entries = state.kind === "checked" ? state.diagnostics : [];
  let result: keyof typeof statusText = state.kind;
  if (entries.length) result = entries.some(({ severity }) => severity === 1) ? "error" : "notes";
  status.textContent = statusText[result];
  status.dataset.state = result;
  const checking = state.kind === "checking";
  diagnosticsPanel.setAttribute("aria-busy", String(checking));
  diagnosticsPanel.inert = checking;
  if (checking) return;

  editor.showMarkers(entries);
  editor.updateOutline(state.kind === "checked" ? state.symbols : []);

  const items = entries.map(({ range, message }) => {
    const item = document.createElement("li");
    const button = document.createElement("button");
    button.type = "button";
    button.textContent = `${range.start.line + 1}行目 · ${message}`;
    button.addEventListener("click", () => editor.reveal(range));
    item.append(button);
    return item;
  });
  if (state.kind === "failed") {
    const item = document.createElement("li");
    item.textContent = state.message;
    items.push(item);
  }
  diagnostics.replaceChildren(...items);
  diagnostics.hidden = items.length === 0;
}

const workerUrl = new URL("../playground/backend/worker.js", document.baseURI);
const checker = connectChecker(new Worker(workerUrl), editor.model, render);
navigate = checker.navigate;
editor.model.onDidChangeContent(checker.documentChanged);

const stepLinks = document.querySelectorAll<HTMLAnchorElement>(".steps a");
const previous = element<HTMLAnchorElement>("#previous-step");
const next = element<HTMLAnchorElement>("#next-step");
const folio = element("#lesson-folio");
// Each neighbour link names the lesson it opens by the lesson's heading.
function setLink(link: HTMLAnchorElement, target: (typeof lessons)[number] | undefined) {
  link.hidden = target === undefined;
  if (!target) return;
  link.href = `#${target.id}`;
  element(`#${link.id} .pager-title`).textContent = element(
    `[data-lesson="${target.id}"] h2`,
  ).textContent;
}

function showLesson(focus: boolean) {
  const id = lessons[current].id;
  for (const { id: sectionId } of lessons) {
    element(`[data-lesson="${sectionId}"]`).hidden = sectionId !== id;
  }
  for (const link of stepLinks) {
    if (link.hash === `#${id}`) link.setAttribute("aria-current", "step");
    else link.removeAttribute("aria-current");
  }
  setLink(previous, lessons[current - 1]);
  setLink(next, lessons[current + 1]);
  folio.textContent = `${current + 1} / ${lessons.length}`;
  if (focus) element(`[data-lesson="${id}"] h2`).focus();
}

showLesson(false);
window.addEventListener("hashchange", () => {
  const index = indexInUrl();
  if (index === current) return;
  drafts.set(lessons[current].id, editor.model.getValue());
  current = index;
  const lesson = lessons[current];
  diagnostics.hidden = true;
  editor.showMarkers([]);
  editor.updateOutline([]);
  editor.replaceSource(drafts.get(lesson.id) ?? lesson.starter, { resetUndo: true });
  showLesson(true);
});

element("#reset").addEventListener("click", () => editor.replaceSource(lessons[current].starter));
for (const button of document.querySelectorAll<HTMLButtonElement>(".symbols button")) {
  button.addEventListener("click", () => editor.insertSymbol(button.textContent.trim()));
}

addCopyButtons(element(".lesson"), {
  copy: "コピー",
  copied: "コピーしました",
  failed: "コピーできませんでした",
  announceCopied: "クリップボードにコピーしました",
  announceFailed: "コピーできませんでした",
  label: (language) => (language === "agda" ? "Agda のコードをコピー" : "コードをコピー"),
});
