// A lexical scan for interaction points: `?` standing alone as a name and
// `{! … !}` blocks, outside comments, pragmas and strings. The server's
// `ag2o/goals` is authoritative; this scan places goal decorations and lets
// goal navigation work before the first check and with servers that lack
// the ag2o extensions.

import type { Goal, Range } from "./protocol";

export type Hole = { range: Range; contents?: string };

// Agda names end at whitespace and these characters.
const delimiter = /[\s.;{}()@"⦃⦄]/;

export function scanHoles(text: string): Hole[] {
  const holes: Hole[] = [];
  const lineStarts = [0];
  for (let i = 0; i < text.length; i++) if (text.charCodeAt(i) === 10) lineStarts.push(i + 1);
  const position = (offset: number) => {
    let low = 0;
    let high = lineStarts.length - 1;
    while (low < high) {
      const middle = (low + high + 1) >> 1;
      if (lineStarts[middle] <= offset) low = middle;
      else high = middle - 1;
    }
    return { line: low, character: offset - lineStarts[low] };
  };
  const boundary = (offset: number) =>
    offset < 0 || offset >= text.length || delimiter.test(text[offset]);

  let i = 0;
  while (i < text.length) {
    if (text.startsWith("{-", i)) {
      i = skipNested(text, i, "{-", "-}");
    } else if (text.startsWith("{!", i)) {
      const end = skipNested(text, i, "{!", "!}");
      const inner = text.slice(i + 2, Math.max(i + 2, end - 2)).trim();
      holes.push({
        range: { start: position(i), end: position(end) },
        ...(inner === "" ? {} : { contents: inner }),
      });
      i = end;
    } else if (text.startsWith("--", i) && lineComment(text, i)) {
      const newline = text.indexOf("\n", i);
      i = newline === -1 ? text.length : newline;
    } else if (text[i] === '"') {
      i++;
      while (i < text.length && text[i] !== '"' && text[i] !== "\n") i += text[i] === "\\" ? 2 : 1;
      i++;
    } else if (text[i] === "?" && boundary(i - 1) && boundary(i + 1)) {
      holes.push({ range: { start: position(i), end: position(i + 1) } });
      i++;
    } else if (!delimiter.test(text[i])) {
      // Skip the rest of a name, so `a?b` and `?x` are not holes.
      const start = i;
      while (i < text.length && !delimiter.test(text[i])) {
        if (i > start && (text.startsWith("{-", i) || text.startsWith("{!", i))) break;
        i++;
      }
    } else {
      i++;
    }
  }
  return holes;
}

/** A `--` run starts a comment unless a symbol character continues it. */
function lineComment(text: string, i: number): boolean {
  let j = i;
  while (text[j] === "-") j++;
  return j >= text.length || !/[!#$%&*+./<=>?@\\^|~:]/.test(text[j]);
}

/** The offset after the block that opens at `i`, or the end of the text. */
function skipNested(text: string, i: number, open: string, close: string): number {
  let depth = 0;
  let j = i;
  while (j < text.length) {
    if (text.startsWith(open, j)) {
      depth++;
      j += open.length;
    } else if (text.startsWith(close, j)) {
      depth--;
      j += close.length;
      if (depth === 0) return j;
    } else {
      j++;
    }
  }
  return text.length;
}

/** Goals from the scan, numbered in source order like Agda's, without types. */
export function scannedGoals(text: string): Goal[] {
  return scanHoles(text).map((hole, index) => ({
    id: String(index),
    range: hole.range,
    type: { text: "?" },
    context: [],
    ...(hole.contents === undefined ? {} : { contents: hole.contents }),
  }));
}
