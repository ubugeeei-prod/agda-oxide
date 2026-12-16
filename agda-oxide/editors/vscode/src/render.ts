// Rendering of the checker's `Display` values to HTML for the infoview.
// Every piece of text passes through `escape`; class names come from fixed
// lists; definitions become indices into a table the extension host keeps,
// so the webview never receives a URI it could be tricked into opening.

import type { Display, Location, Span, SpanKind } from "./protocol";

const escapes: Record<string, string> = {
  "&": "&amp;",
  "<": "&lt;",
  ">": "&gt;",
  '"': "&quot;",
  "'": "&#39;",
};

export function escape(text: string): string {
  return text.replace(/[&<>"']/g, (character) => escapes[character]);
}

const kinds: ReadonlySet<SpanKind> = new Set<SpanKind>([
  "name",
  "constructor",
  "function",
  "postulate",
  "datatype",
  "record",
  "field",
  "bound",
  "meta",
  "keyword",
  "literal",
]);

/** Collects what rendered HTML refers to by index. */
export class Refs {
  readonly locations: Location[] = [];
  readonly texts: string[] = [];

  location(location: Location): number {
    this.locations.push(location);
    return this.locations.length - 1;
  }

  text(text: string): number {
    this.texts.push(text);
    return this.texts.length - 1;
  }
}

/** UTF-16 ranges `[start, end)` to mark as changed. */
export type Marks = readonly (readonly [number, number])[];

function validSpans(display: Display): Span[] {
  const length = display.text.length;
  return (display.spans ?? []).filter(
    (span) =>
      Number.isInteger(span.start) &&
      Number.isInteger(span.end) &&
      span.start >= 0 &&
      span.start < span.end &&
      span.end <= length,
  );
}

/**
 * Renders `display` as inline HTML. Names with a definition get
 * `data-loc`; ranges in `marks` are wrapped in `<mark class="diff">`.
 */
export function renderDisplay(display: Display, refs: Refs, marks: Marks = []): string {
  const text = display.text;
  const spans = validSpans(display);
  const cuts = new Set<number>([0, text.length]);
  for (const span of spans) cuts.add(span.start).add(span.end);
  for (const [start, end] of marks) {
    if (start >= 0 && start < end && end <= text.length) cuts.add(start).add(end);
  }
  const points = [...cuts].sort((a, b) => a - b);
  const locationIds = new Map<Span, number>();
  let html = "";
  let open: { span?: Span; marked: boolean } | undefined;
  let buffer = "";
  const flush = () => {
    if (open === undefined || buffer === "") return;
    let piece = escape(buffer);
    const span = open.span;
    if (span !== undefined) {
      const kind = kinds.has(span.kind) ? span.kind : "name";
      let attributes = `class="tok tok-${kind}"`;
      if (span.definition !== undefined) {
        let id = locationIds.get(span);
        if (id === undefined) {
          id = refs.location(span.definition);
          locationIds.set(span, id);
        }
        attributes += ` data-loc="${id}" tabindex="0" role="link"`;
      }
      piece = `<span ${attributes}>${piece}</span>`;
    }
    if (open.marked) piece = `<mark class="diff">${piece}</mark>`;
    html += piece;
    buffer = "";
  };
  for (let i = 0; i + 1 < points.length; i++) {
    const start = points[i];
    const end = points[i + 1];
    const span = innermost(spans, start, end);
    const marked = marks.some(([a, b]) => a <= start && end <= b);
    if (open === undefined || open.span !== span || open.marked !== marked) {
      flush();
      open = { span, marked };
    }
    buffer += text.slice(start, end);
  }
  flush();
  return html;
}

function innermost(spans: readonly Span[], start: number, end: number): Span | undefined {
  let best: Span | undefined;
  for (const span of spans) {
    if (span.start > start || span.end < end) continue;
    if (best === undefined || span.end - span.start < best.end - best.start) best = span;
  }
  return best;
}

// Tokens for the goal diff: runs of name characters, single delimiters and
// whitespace runs, so a changed argument marks that argument only.
const token = /\s+|[(){}⦃⦄;]|[^\s(){}⦃⦄;]+/gu;

/** Bound on the token product the diff spends before giving up. */
export const diffBudget = 250_000;

/**
 * The ranges of `after` that are not part of a longest common token
 * subsequence with `before`. Whitespace never counts as changed. Returns no
 * marks when the inputs are too large to compare within `diffBudget`.
 */
export function diffMarks(before: string, after: string): [number, number][] {
  if (before === after) return [];
  const a = before.match(token) ?? [];
  const b = after.match(token) ?? [];
  if (a.length * b.length > diffBudget) return [];
  // lengths[i][j]: LCS length of a[i..] and b[j..].
  const width = b.length + 1;
  const lengths = new Uint32Array((a.length + 1) * width);
  for (let i = a.length - 1; i >= 0; i--) {
    for (let j = b.length - 1; j >= 0; j--) {
      lengths[i * width + j] =
        a[i] === b[j]
          ? lengths[(i + 1) * width + j + 1] + 1
          : Math.max(lengths[(i + 1) * width + j], lengths[i * width + j + 1]);
    }
  }
  const marks: [number, number][] = [];
  let offset = 0;
  let i = 0;
  for (let j = 0; j < b.length; j++) {
    const piece = b[j];
    let common = false;
    while (i < a.length) {
      if (a[i] === piece && lengths[i * width + j] === lengths[(i + 1) * width + j + 1] + 1) {
        common = true;
        i++;
        break;
      }
      if (lengths[(i + 1) * width + j] >= lengths[i * width + j + 1]) i++;
      else break;
    }
    if (!common && !/^\s+$/u.test(piece)) {
      const last = marks.at(-1);
      const gapIsSpace = last !== undefined && /^\s*$/u.test(after.slice(last[1], offset));
      if (last !== undefined && gapIsSpace) last[1] = offset + piece.length;
      else marks.push([offset, offset + piece.length]);
    }
    offset += piece.length;
  }
  return marks;
}

/** Plain text of a display, for copying. */
export function plain(display: Display): string {
  return display.text;
}
