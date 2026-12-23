// Printed terms as DOM: semantic spans become hoverable, clickable names;
// brackets become foldable groups, which tree mode lays out as an outline;
// and diff marks highlight what changed since the previous state.

import type { Mark } from "./diff";
import type { Display, Span } from "./protocol";

const pairs: Record<string, string> = { "(": ")", "{": "}", "⦃": "⦄", "[": "]" };
const closingBrackets = new Set(Object.values(pairs));

/** Matched bracket pairs of a text, by the open bracket's offset. Unmatched
    brackets stay plain text. */
export const groups = (text: string): Map<number, number> => {
  const out = new Map<number, number>();
  const stack: { at: number; close: string }[] = [];
  for (let k = 0; k < text.length; k++) {
    const char = text[k];
    const close = pairs[char];
    if (close) stack.push({ at: k, close });
    else if (closingBrackets.has(char)) {
      const top = stack.length - 1;
      // Pop to the matching opener; inner unmatched openers stay plain.
      let match = top;
      while (match >= 0 && stack[match].close !== char) match--;
      if (match < 0) continue;
      out.set(stack[match].at, k);
      stack.length = match;
    }
  }
  return out;
};

/** The shortest group that gets a fold control. */
export const foldable = 12;

const spanFor = new WeakMap<Element, Span>();

/** The semantic span an element of a rendered display stands for. */
export const spanOf = (element: Element): Span | undefined => {
  const owner = element.closest("[data-span]");
  return owner ? spanFor.get(owner) : undefined;
};

/** The spans of a display that are sorted, disjoint and within its text, as
    the protocol promises them; the others are ignored. */
const validSpans = ({ text, spans }: Display): Span[] => {
  const valid: Span[] = [];
  let last = 0;
  for (const span of spans ?? []) {
    if (span.start < last || span.end <= span.start || span.end > text.length) continue;
    valid.push(span);
    last = span.end;
  }
  return valid;
};

const bracket = (side: "open" | "close", text: string) => {
  const element = document.createElement("span");
  element.className = `bracket ${side}`;
  element.textContent = text;
  return element;
};

/** What a piece of text between two cuts is. */
type Role = { span?: Span; index: number; changed: boolean; matched: boolean };

const pieceElement = (text: string, { span, index, changed, matched }: Role) => {
  const element = document.createElement(span ? "span" : changed ? "ins" : "mark");
  if (span) {
    element.className = `tok k-${span.kind}`;
    element.dataset.span = String(index);
    if (span.definition || span.term) element.classList.add("link");
    spanFor.set(element, span);
  }
  if (changed) element.classList.add("changed");
  if (matched) element.classList.add("matched");
  element.textContent = text;
  return element;
};

/** Render a display. `inserted` marks the changed ranges; `highlight` the
    offsets a filter matched. */
export const renderDisplay = (
  display: Display,
  options: { inserted?: readonly Mark[]; highlight?: readonly number[]; className?: string } = {},
): HTMLElement => {
  const text = display.text;
  const root = document.createElement("span");
  root.className = options.className ? `display ${options.className}` : "display";
  const spans = validSpans(display);
  const inserted = options.inserted ?? [];
  const highlight = new Set(options.highlight ?? []);
  const closerOf = groups(text);
  const closers = new Set(closerOf.values());
  // Each piece between two cuts has one role; a bracket is a piece alone.
  const cuts = new Set<number>([0, text.length]);
  for (const { start, end } of spans) cuts.add(start).add(end);
  for (const { start, end } of inserted)
    cuts.add(Math.min(start, text.length)).add(Math.min(end, text.length));
  for (const offset of [...closerOf.keys(), ...closers, ...highlight])
    cuts.add(offset).add(offset + 1);
  const offsets = [...cuts].sort((a, b) => a - b);
  const stack: HTMLElement[] = [root];
  let spanIndex = 0;
  let markIndex = 0;
  for (let k = 0; k + 1 < offsets.length; k++) {
    const start = offsets[k];
    const end = offsets[k + 1];
    const parent = stack[stack.length - 1];
    const close = closerOf.get(start);
    if (close !== undefined) {
      const group = document.createElement("span");
      group.className = close - start >= foldable ? "group foldable" : "group";
      group.append(bracket("open", text[start]));
      parent.append(group);
      stack.push(group);
      continue;
    }
    if (closers.has(start) && stack.length > 1) {
      parent.append(bracket("close", text[start]));
      stack.pop();
      continue;
    }
    while (spanIndex < spans.length && spans[spanIndex].end <= start) spanIndex++;
    while (markIndex < inserted.length && inserted[markIndex].end <= start) markIndex++;
    const span = spans[spanIndex] && spans[spanIndex].start <= start ? spans[spanIndex] : undefined;
    const changed = inserted[markIndex] !== undefined && inserted[markIndex].start <= start;
    const matched = highlight.has(start) && end === start + 1;
    const piece = text.slice(start, end);
    parent.append(
      span || changed || matched
        ? pieceElement(piece, { span, index: spanIndex, changed, matched })
        : piece,
    );
  }
  return root;
};

/** Render a display's removed text, with the deleted ranges struck out. */
export const renderRemoved = (text: string, deleted: readonly Mark[]): HTMLElement => {
  const root = document.createElement("span");
  root.className = "display removed";
  let at = 0;
  for (const mark of deleted) {
    if (mark.start > at) root.append(text.slice(at, mark.start));
    const del = document.createElement("del");
    del.textContent = text.slice(mark.start, mark.end);
    root.append(del);
    at = mark.end;
  }
  if (at < text.length) root.append(text.slice(at));
  return root;
};

/** Fold or unfold the group of a bracket. Returns whether it was one. */
export const toggleFold = (target: Element): boolean => {
  const bracket = target.closest(".bracket.open");
  const group = bracket?.parentElement;
  if (!group?.classList.contains("foldable")) return false;
  group.classList.toggle("folded");
  return true;
};

/** Fold every foldable group deeper than `depth` inside `root`. */
export const foldDeeperThan = (root: Element, depth: number) => {
  for (const group of root.querySelectorAll<HTMLElement>(".group.foldable")) {
    let level = 0;
    for (let up = group.parentElement; up && up !== root; up = up.parentElement)
      if (up.classList.contains("group")) level++;
    group.classList.toggle("folded", level >= depth);
  }
};
