// Names in printed terms: a tooltip with what the checker resolved, a click
// to jump to the definition in the editor, and, when the server offers
// `ag2o/explore`, modified clicks that expand the sub-term in place.

import { renderDisplay, spanOf, toggleFold } from "./display";
import { h } from "./dom";
import { fileName, type Display, type Location, type Span } from "./protocol";

export type ExploreAction = "normalise" | "implicit" | "unfold" | "type";

export type NameActions = {
  reveal: (location: Location) => void;
  /** Expand a sub-term, or `undefined` when exploring is unavailable. */
  explore?: (term: string, action: ExploreAction) => Promise<Display>;
  /** The signature the server's hover gives at a definition. */
  signature?: (location: Location) => Promise<string | undefined>;
};

const kindLabel: Record<Span["kind"], string> = {
  name: "name",
  constructor: "constructor",
  function: "function",
  postulate: "postulate",
  datatype: "data type",
  record: "record type",
  field: "field",
  bound: "bound variable",
  meta: "metavariable",
  keyword: "keyword",
  literal: "literal",
};

const actionFor = (event: MouseEvent): ExploreAction | undefined =>
  event.altKey
    ? "normalise"
    : event.shiftKey
      ? "implicit"
      : event.metaKey || event.ctrlKey
        ? "unfold"
        : undefined;

/** Install click handling on `root` and the tooltip on `layer`, a
    positioned ancestor that outlives re-rendering. */
export const installNames = (root: HTMLElement, layer: HTMLElement, actions: () => NameActions) => {
  const tooltip = h("div", { class: "tooltip", role: "tooltip", hidden: true });
  layer.append(tooltip);
  let shownFor: Element | undefined;
  const hide = () => {
    tooltip.hidden = true;
    shownFor?.classList.remove("hover");
    for (const part of root.querySelectorAll(".hover")) part.classList.remove("hover");
    shownFor = undefined;
  };
  const show = (element: Element, span: Span) => {
    if (shownFor === element) return;
    hide();
    shownFor = element;
    // Every part of a span split by brackets or marks lights up together.
    const owner = element.closest(".display");
    for (const part of owner?.querySelectorAll(
      `[data-span="${(element as HTMLElement).dataset.span}"]`,
    ) ?? [])
      part.classList.add("hover");
    const explore = actions().explore && span.term;
    tooltip.replaceChildren(
      h("div", { class: "tip-kind" }, kindLabel[span.kind] ?? span.kind),
      span.definition
        ? h(
            "div",
            { class: "tip-where" },
            `${fileName(span.definition.uri)}:${span.definition.range.start.line + 1}`,
          )
        : "",
      h(
        "div",
        { class: "tip-hint" },
        [
          span.definition ? "click: definition" : "",
          explore ? "⌥ normalise · ⇧ implicit · ⌘ unfold" : "",
        ]
          .filter(Boolean)
          .join(" · "),
      ),
    );
    const { signature } = actions();
    if (span.definition && signature) {
      const slot = h("pre", { class: "tip-type" });
      tooltip.insertBefore(slot, tooltip.children[1] ?? null);
      void signature(span.definition).then((text) => {
        if (shownFor === element && text) slot.textContent = text;
        else slot.remove();
      });
    }
    tooltip.hidden = false;
    const box = element.getBoundingClientRect();
    const host = layer.getBoundingClientRect();
    tooltip.style.left = `${Math.max(4, Math.min(box.left - host.left, host.width - 260))}px`;
    tooltip.style.top = `${box.bottom - host.top + 4}px`;
  };
  root.addEventListener("pointerover", (event) => {
    const target = event.target as Element;
    const token = target.closest?.("[data-span]");
    const span = token && spanOf(token);
    if (token && span) show(token, span);
    else if (!target.closest?.(".tooltip")) hide();
  });
  root.addEventListener("pointerleave", hide);
  root.addEventListener("click", (event) => {
    const target = event.target as Element;
    if (toggleFold(target)) return;
    const token = target.closest("[data-span]");
    const span = token && spanOf(token);
    if (!token || !span) return;
    const action = actionFor(event);
    const { explore, reveal } = actions();
    if (action && explore && span.term) {
      event.preventDefault();
      void expand(token as HTMLElement, explore(span.term, action));
    } else if (span.definition) reveal(span.definition);
  });
};

/** Replace a token by its expansion, with a control that restores it. */
const expand = async (token: HTMLElement, result: Promise<Display>) => {
  token.classList.add("pending");
  let display: Display;
  try {
    display = await result;
  } catch (error) {
    token.classList.remove("pending");
    token.title = error instanceof Error ? error.message : String(error);
    return;
  }
  const original = token.cloneNode(true) as HTMLElement;
  const restore = h("button", { type: "button", class: "restore", title: "Restore" }, "↺");
  const expanded = h("span", { class: "explored" }, renderDisplay(display), restore);
  restore.addEventListener("click", (event) => {
    event.stopPropagation();
    expanded.replaceWith(original);
  });
  token.replaceWith(expanded);
};

/** The first name with a definition in a rendered element, for keyboard
    navigation from a context row. */
export const firstDefinition = (element: Element): Location | undefined => {
  for (const token of element.querySelectorAll("[data-span]")) {
    const span = spanOf(token);
    if (span?.definition) return span.definition;
  }
  return undefined;
};

/** The plain text of an LSP hover's contents, without Markdown code fences,
    bounded to a few lines for a tooltip. */
export const hoverText = (contents: unknown): string | undefined => {
  const piece = (value: unknown): string =>
    typeof value === "string"
      ? value
      : typeof value === "object" && value !== null && "value" in value
        ? String((value as { value: unknown }).value)
        : "";
  const text = (Array.isArray(contents) ? contents.map(piece) : [piece(contents)])
    .join("\n")
    .split("\n")
    .filter((line) => !line.startsWith("```"))
    .join("\n")
    .trim();
  if (!text) return undefined;
  const lines = text.split("\n");
  const shown = lines.slice(0, 6).join("\n");
  return shown.length > 400 || lines.length > 6 ? `${shown.slice(0, 400)}…` : shown;
};
