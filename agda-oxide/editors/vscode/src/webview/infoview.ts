// The infoview's script inside the webview. The host sends rendered,
// escaped HTML; this script only attaches behaviour: buttons and names post
// messages back, hover cards are filled with `textContent`, and the context
// filter and the open state of collapsible sections survive re-renders.

import type { FromWebview, ToWebview } from "../infoview_messages";

type VsCodeApi = {
  postMessage(message: FromWebview): void;
  getState(): unknown;
  setState(state: unknown): void;
};

declare function acquireVsCodeApi(): VsCodeApi;

const vscode = acquireVsCodeApi();
const root = document.getElementById("root") as HTMLElement;
const search = document.getElementById("search") as HTMLInputElement;
const tooltip = document.getElementById("tooltip") as HTMLElement;

type Saved = { query: string; closed: string[] };
const saved = (vscode.getState() as Saved | undefined) ?? { query: "", closed: [] };
search.value = saved.query;
const closed = new Set(saved.closed);

function save(): void {
  vscode.setState({ query: search.value, closed: [...closed] } satisfies Saved);
}

/** A key that identifies a collapsible section across renders. */
function sectionKey(details: HTMLDetailsElement): string {
  const goal = details.closest("[data-goal]")?.getAttribute("data-goal") ?? "";
  const pinned = details.closest(".pinned") === null ? "" : "pinned:";
  return `${pinned}${goal}:${details.className}`;
}

function applyFilter(): void {
  const query = search.value.trim().toLowerCase();
  for (const item of root.querySelectorAll<HTMLElement>("li.hyp")) {
    const text = (item.dataset.search ?? "").toLowerCase();
    item.hidden = query !== "" && !text.includes(query);
  }
}

function render(html: string): void {
  hideTooltip();
  // The host escapes every text and attribute it puts in `html`.
  root.innerHTML = html;
  for (const details of root.querySelectorAll<HTMLDetailsElement>("details")) {
    if (closed.has(sectionKey(details))) details.open = false;
    details.addEventListener("toggle", () => {
      const key = sectionKey(details);
      if (details.open) closed.delete(key);
      else closed.add(key);
      save();
    });
  }
  applyFilter();
}

function numberData(element: HTMLElement, name: string): number | undefined {
  const value = element.dataset[name];
  if (value === undefined) return undefined;
  const parsed = Number(value);
  return Number.isSafeInteger(parsed) ? parsed : undefined;
}

function activate(target: HTMLElement): void {
  const action = target.closest<HTMLElement>("[data-action]");
  if (action !== null) {
    if (action.dataset.action === "pause") {
      const pressed = action.getAttribute("aria-pressed") !== "true";
      action.setAttribute("aria-pressed", String(pressed));
    }
    vscode.postMessage({
      type: "action",
      action: action.dataset.action as never,
      goal: action.dataset.goal,
      name: action.dataset.name,
      pin: action.dataset.pin,
      text: numberData(action, "text"),
      index: numberData(action, "index"),
      line: numberData(action, "line"),
      character: numberData(action, "character"),
    });
    return;
  }
  const name = target.closest<HTMLElement>("[data-loc]");
  if (name !== null) {
    const loc = numberData(name, "loc");
    if (loc !== undefined) vscode.postMessage({ type: "goto", loc });
  }
}

document.addEventListener("click", (event) => {
  if (event.target instanceof HTMLElement) activate(event.target);
});

document.addEventListener("keydown", (event) => {
  const target = event.target;
  if (event.key === "/" && target !== search) {
    event.preventDefault();
    search.focus();
    return;
  }
  if (event.key === "Escape") {
    hideTooltip();
    if (target === search) {
      search.value = "";
      applyFilter();
      save();
    }
    return;
  }
  if (target instanceof HTMLElement && target.dataset.loc !== undefined && event.key === "Enter") {
    event.preventDefault();
    activate(target);
  }
  // j and k move between goal sections, as in a list.
  if ((event.key === "j" || event.key === "k") && target !== search) {
    const sections = [...root.querySelectorAll<HTMLElement>("section.goal header button.link")];
    if (sections.length === 0) return;
    const current = sections.findIndex((element) => element === document.activeElement);
    const next = event.key === "j" ? current + 1 : current - 1;
    sections[(next + sections.length) % sections.length].focus();
  }
});

search.addEventListener("input", () => {
  applyFilter();
  save();
});

// Hover cards for names with a definition.
let hoverId = 0;
let hoverTimer: ReturnType<typeof setTimeout> | undefined;
let hovered: HTMLElement | undefined;

function hideTooltip(): void {
  if (hoverTimer !== undefined) clearTimeout(hoverTimer);
  hovered = undefined;
  tooltip.hidden = true;
}

function requestHover(element: HTMLElement): void {
  const loc = numberData(element, "loc");
  if (loc === undefined) return;
  hideTooltip();
  hovered = element;
  hoverTimer = setTimeout(() => {
    hoverId++;
    vscode.postMessage({ type: "hover", id: hoverId, loc });
  }, 250);
}

root.addEventListener("mouseover", (event) => {
  const element = (event.target as HTMLElement).closest<HTMLElement>("[data-loc]");
  if (element !== null && element !== hovered) requestHover(element);
});
root.addEventListener("mouseout", (event) => {
  const to = event.relatedTarget as Node | null;
  if (hovered !== undefined && (to === null || !hovered.contains(to)) && !tooltip.contains(to))
    hideTooltip();
});
root.addEventListener("focusin", (event) => {
  const element = event.target as HTMLElement;
  if (element.dataset.loc !== undefined) requestHover(element);
});

function showHover(message: Extract<ToWebview, { type: "hover" }>): void {
  if (message.id !== hoverId || hovered === undefined) return;
  tooltip.replaceChildren();
  const title = document.createElement("div");
  title.className = "tooltip-title";
  title.textContent = message.title;
  tooltip.append(title);
  if (message.body !== "") {
    const body = document.createElement("pre");
    body.textContent = message.body;
    tooltip.append(body);
  }
  if (message.preview !== undefined && message.preview !== "") {
    const preview = document.createElement("pre");
    preview.className = "preview";
    preview.textContent = message.preview;
    tooltip.append(preview);
  }
  const box = hovered.getBoundingClientRect();
  tooltip.style.left = `${Math.max(4, Math.min(box.left, window.innerWidth - 360))}px`;
  tooltip.style.top = `${box.bottom + 4}px`;
  tooltip.hidden = false;
}

window.addEventListener("message", (event: MessageEvent<ToWebview>) => {
  const message = event.data;
  if (message.type === "render") render(message.html);
  else if (message.type === "hover") showHover(message);
  else if (message.type === "paused") {
    document
      .querySelector('[data-action="pause"]')
      ?.setAttribute("aria-pressed", String(message.paused));
  }
});

vscode.postMessage({ type: "ready" });
