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
  /** What the server's hover says at a definition. */
  signature?: (location: Location) => Promise<HoverParts | undefined>;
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

const actionFor = (event: MouseEvent): ExploreAction | undefined => {
  if (event.altKey) return "normalise";
  if (event.shiftKey) return "implicit";
  if (event.metaKey || event.ctrlKey) return "unfold";
  return undefined;
};

/** A muted line under the signature: the kind and where it is defined. */
const captionOf = ({ kind, definition }: Span) =>
  h(
    "div",
    { class: "tip-kind" },
    h("strong", {}, kindLabel[kind] ?? kind),
    definition &&
      h(
        "span",
        { class: "tip-where" },
        ` · ${fileName(definition.uri)}:${definition.range.start.line + 1}`,
      ),
  );

/** The clicks a name answers to, or `undefined` when there are none. */
const hintsOf = (span: Span, explorable: boolean) => {
  const hints: [key: string, what: string][] = [];
  if (span.definition) hints.push(["click", "definition"]);
  if (explorable) hints.push(["⌥", "normalise"], ["⇧", "implicit"], ["⌘", "unfold"]);
  if (hints.length === 0) return undefined;
  return h(
    "div",
    { class: "tip-hint" },
    ...hints.map(([key, what]) => h("span", {}, h("kbd", {}, key), ` ${what}`)),
  );
};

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
    const { explore, signature } = actions();
    // A hover card as the editor draws one: the signature first, then a
    // muted caption, the members and the documentation, and the actions.
    const slot = h("pre", { class: "tip-type" }, element.textContent ?? "");
    const caption = captionOf(span);
    tooltip.replaceChildren(slot, caption);
    const hints = hintsOf(span, Boolean(explore && span.term));
    if (hints) tooltip.append(hints);
    if (span.definition && signature) {
      void signature(span.definition).then((parts) => {
        if (shownFor !== element || !parts) return;
        slot.textContent = parts.signature;
        if (parts.caption) caption.replaceChildren(parts.caption);
        const extra: HTMLElement[] = [];
        if (parts.members) extra.push(h("pre", { class: "tip-members" }, parts.members));
        if (parts.doc) extra.push(h("div", { class: "tip-doc" }, parts.doc));
        caption.after(...extra);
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

/** A hover's parts: the first code block is the signature, the first
    line of prose its caption, a later code block the members, and the
    rest of the prose the documentation. Markdown emphasis and code marks
    are dropped; each part is bounded for a card. */
export type HoverParts = { signature: string; caption?: string; members?: string; doc?: string };

/** The Markdown of one part of a hover's contents. */
const piece = (value: unknown): string => {
  if (typeof value === "string") return value;
  if (typeof value !== "object" || value === null || !("value" in value)) return "";
  const text = String(value.value);
  return "language" in value ? `\`\`\`\n${text}\n\`\`\`` : text;
};

const plain = (text: string) =>
  text
    .replace(/\*\*([^*]+)\*\*/g, "$1")
    .replace(/`([^`]+)`/g, "$1")
    .replace(/\[([^\]]+)\]\([^)]*\)/g, "$1")
    .trim();

const bound = (text: string, lines: number, chars: number) => {
  const all = text.split("\n");
  const shown = all.slice(0, lines).join("\n");
  return shown.length > chars || all.length > lines ? `${shown.slice(0, chars)}…` : shown;
};

export const hoverParts = (contents: unknown): HoverParts | undefined => {
  const markdown = (Array.isArray(contents) ? contents.map(piece) : [piece(contents)]).join("\n\n");
  const blocks: string[] = [];
  const prose: string[] = [];
  let label: string | undefined;
  let members: string | undefined;
  for (const [index, part] of markdown.split(/^```[^\n]*$/m).entries()) {
    const text = part.replace(/^\n|\n$/g, "");
    if (index % 2 === 1) {
      if (text.trim()) blocks.push(text);
      continue;
    }
    for (const paragraph of text.split(/\n\s*\n|^---+$/m)) {
      const line = plain(paragraph.replace(/^-{3,}$/gm, ""));
      if (line) prose.push(line);
    }
    // A prose part ending in a colon labels the code block after it.
    if (blocks.length > 0 && /:\s*$/.test(text)) label = prose.pop();
  }
  if (blocks.length === 0 && prose.length === 0) return undefined;
  const signature = bound(blocks[0] ?? prose.shift()!, 8, 600);
  if (blocks.length > 1) members = `${label ? `${label}\n` : ""}${bound(blocks[1], 6, 400)}`;
  const caption = prose.shift();
  const doc = prose.length > 0 ? bound(prose.join("\n"), 4, 320) : undefined;
  return { signature, caption, members, doc };
};
