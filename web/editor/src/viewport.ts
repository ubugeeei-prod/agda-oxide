// The visible document. Each line has one text node. CSS highlights and
// a separate selection layer leave the text layout intact.
import type { Doc } from "./core";
import { lexLine, type Token } from "./lexer";

/** A diagnostic in document offsets. */
export type Mark = { from: number; to: number; severity: "error" | "warning"; message: string };

/** Semantic tokens of one revision, by line. */
export type SemanticTokens = { version: number; lines: Map<number, Token[]> };

export const lineHeight = 22;
const margin = 8;
const drawnCursors = 2000;
const gutterWidth = 72;
/** Wrapping measures every line on each change, so it stops at this size. */
export const wrapLimit = 20_000;

type Caret = { node: Node; offset: number };

type RenderedLine = { element: HTMLElement; text: string };

/** The ranges of each highlight, by the highlight's name. */
type HighlightRanges = Map<string, StaticRange[]>;

export abstract class EditorViewport {
  doc: Doc;
  /** Counts every change of the document, including opening another one;
   * the checker and the semantic tokens name revisions by it. */
  revision = 0;
  protected readonly scroller: HTMLElement;
  private readonly spacer: HTMLElement;
  private readonly gutter: HTMLElement;
  protected readonly lines: HTMLElement;
  protected readonly overlay: HTMLElement;
  private readonly status: HTMLElement;
  /** The rendered lines, by line number, with the text each shows. */
  private rendered = new Map<number, RenderedLine>();
  private frame = 0;
  protected composition?: { from: number; to: number };
  private marks: Mark[] = [];
  private semantic?: SemanticTokens;
  /** When wrapping, the visual rows before each line and the row width. */
  private wrapped?: { rows: Int32Array; columns: number; width: number };

  constructor(
    readonly root: HTMLElement,
    doc: Doc,
  ) {
    this.doc = doc;
    root.classList.add("agx-editor");
    root.setAttribute("role", "textbox");
    root.setAttribute("aria-multiline", "true");
    root.tabIndex = 0;
    this.scroller = append(root, "div", "agx-scroller");
    this.spacer = append(this.scroller, "div", "agx-spacer");
    this.gutter = append(this.spacer, "div", "agx-gutter");
    this.gutter.setAttribute("aria-hidden", "true");
    this.lines = append(this.spacer, "div", "agx-lines");
    this.overlay = append(this.spacer, "div", "agx-overlay");
    this.overlay.setAttribute("aria-hidden", "true");
    this.status = append(root, "div", "agx-status");
    this.status.setAttribute("aria-live", "polite");
    new ResizeObserver(() => {
      if (this.wrapped) this.measureRows();
      this.schedule();
    }).observe(this.scroller);
  }

  protected resetDocument(doc: Doc) {
    this.doc = doc;
    this.revision++;
    this.semantic = undefined;
    this.marks = [];
    if (this.wrapped && doc.lineCount > wrapLimit) this.wrapped = undefined;
    if (this.wrapped) this.measureRows();
    this.clearLines();
    this.scroller.scrollTop = 0;
  }

  protected updateDocument(doc: Doc) {
    this.doc = doc;
    this.revision++;
    if (this.wrapped) this.measureRows();
  }

  showMarks(marks: Mark[]) {
    this.marks = marks;
    this.schedule();
  }

  showSemanticTokens(tokens: SemanticTokens) {
    this.semantic = tokens;
    this.schedule();
  }

  schedule() {
    if (this.frame) return;
    this.frame = requestAnimationFrame(() => {
      this.frame = 0;
      this.render();
    });
  }

  // ---------------------------------------------------------------------
  // Layout

  /** Wrap long lines at the width of the editor. Refused for documents
   * over `wrapLimit` lines. */
  setWrap(on: boolean) {
    if (on && this.doc.lineCount > wrapLimit) return false;
    this.wrapped = undefined;
    if (on) this.measureRows();
    this.clearLines();
    this.render();
    return true;
  }

  get wrapping() {
    return this.wrapped !== undefined;
  }

  private measureRows() {
    const probe = document.createElement("span");
    probe.textContent = "0".repeat(64);
    this.lines.append(probe);
    const character = probe.getBoundingClientRect().width / 64 || 8.4;
    probe.remove();
    const width = Math.max(this.scroller.clientWidth - gutterWidth - 24, character * 10);
    const columns = Math.max(10, Math.floor(width / character));
    const count = this.doc.lineCount;
    const texts = this.doc.lines(0, count - 1);
    const rows = new Int32Array(count + 1);
    for (let line = 0; line < count; line++) {
      rows[line + 1] = rows[line] + Math.max(1, Math.ceil((texts[line]?.length ?? 0) / columns));
    }
    this.wrapped = { rows, columns, width: columns * character };
  }

  protected top(line: number) {
    return (this.wrapped ? this.wrapped.rows[line] : line) * lineHeight;
  }

  private lineAtY(y: number) {
    const count = this.doc.lineCount;
    if (!this.wrapped) return Math.max(0, Math.min(count - 1, Math.floor(y / lineHeight)));
    const row = Math.floor(y / lineHeight);
    const { rows } = this.wrapped;
    let lo = 0;
    let hi = count - 1;
    while (lo < hi) {
      const mid = (lo + hi + 1) >> 1;
      if (rows[mid] <= row) lo = mid;
      else hi = mid - 1;
    }
    return lo;
  }

  private clearLines() {
    for (const { element } of this.rendered.values()) element.remove();
    this.rendered.clear();
  }

  // ---------------------------------------------------------------------
  // Rendering

  /** Render the visible lines, their highlights and the selection layer. */
  render() {
    const { doc } = this;
    const lineCount = doc.lineCount;
    this.spacer.style.height = `${this.top(lineCount)}px`;
    this.lines.classList.toggle("agx-wrap", this.wrapped !== undefined);
    const top = this.scroller.scrollTop;
    const height = this.scroller.clientHeight || 600;
    const first = Math.max(0, this.lineAtY(top) - margin);
    const last = Math.min(lineCount - 1, this.lineAtY(top + height) + margin);
    const texts = doc.lines(first, last);
    const visible = new Map<number, RenderedLine>();
    for (let line = first; line <= last; line++) {
      visible.set(line, this.renderLine(line, texts[line - first] ?? ""));
    }
    for (const [line, { element }] of this.rendered) {
      if (!visible.has(line)) element.remove();
    }
    this.rendered = visible;
    this.renderGutter(first, last);
    this.renderHighlights(first, last);
    this.renderSelections(first, last);
  }

  private renderLine(line: number, text: string): RenderedLine {
    let entry = this.rendered.get(line);
    if (!entry) {
      const element = document.createElement("div");
      element.className = "agx-line";
      element.dataset.line = String(line);
      element.append(document.createTextNode(text));
      this.lines.append(element);
      entry = { element, text };
    } else if (entry.text !== text) {
      textNode(entry).data = text;
      entry.text = text;
    }
    entry.element.style.top = `${this.top(line)}px`;
    entry.element.style.width = this.wrapped ? `${this.wrapped.width}px` : "";
    return entry;
  }

  private renderGutter(first: number, last: number) {
    let html = "";
    for (let line = first; line <= last; line++) {
      html += `<div style="top:${this.top(line)}px">${line + 1}</div>`;
    }
    this.gutter.innerHTML = html;
  }

  private renderHighlights(first: number, last: number) {
    const highlights = (CSS as unknown as { highlights?: Map<string, unknown> }).highlights;
    const HighlightClass = (globalThis as { Highlight?: new (...ranges: StaticRange[]) => unknown })
      .Highlight;
    if (!highlights || !HighlightClass) return;
    const groups: HighlightRanges = new Map();
    this.addTokens(groups, first, last);
    for (const { from, to, severity } of this.marks) {
      this.addMarked(groups, `agx-${severity}`, { from, to }, first, last);
    }
    if (this.composition) {
      this.addMarked(groups, "agx-composition", this.composition, first, last);
    }
    for (const name of highlights.keys()) {
      if (name.startsWith("agx-") && !groups.has(name)) highlights.delete(name);
    }
    for (const [name, ranges] of groups) highlights.set(name, new HighlightClass(...ranges));
  }

  private addTokens(groups: HighlightRanges, first: number, last: number) {
    const semantic = this.semantic?.version === this.revision ? this.semantic : undefined;
    let inComment = semantic ? false : this.commentStateBefore(first);
    for (let line = first; line <= last; line++) {
      const entry = this.rendered.get(line);
      if (!entry) continue;
      let tokens: Token[];
      if (semantic) tokens = semantic.lines.get(line) ?? [];
      else ({ tokens, inComment } = lexLine(entry.text, inComment));
      for (const { start, length, type } of tokens) {
        addRange(groups, `agx-${type}`, textNode(entry), start, start + length);
      }
    }
  }

  /** Highlights a span of the document, on its first line at least one
   * character of it. */
  private addMarked(
    groups: HighlightRanges,
    name: string,
    { from, to }: { from: number; to: number },
    first: number,
    last: number,
  ) {
    const firstMarked = this.doc.lineOf(from);
    const lastMarked = this.doc.lineOf(to);
    for (let line = Math.max(firstMarked, first); line <= Math.min(lastMarked, last); line++) {
      const entry = this.rendered.get(line);
      if (!entry) continue;
      const lineStart = this.doc.lineStart(line);
      const start = line === firstMarked ? from - lineStart : 0;
      const end = line === lastMarked ? Math.max(to - lineStart, start + 1) : entry.text.length;
      addRange(groups, name, textNode(entry), start, end);
    }
  }

  /** Whether a block comment is open before line `first`, from a bounded
   * look-back. */
  private commentStateBefore(first: number) {
    const from = Math.max(0, first - 200);
    if (from === first) return false;
    let inComment = false;
    for (const text of this.doc.lines(from, first - 1)) ({ inComment } = lexLine(text, inComment));
    return inComment;
  }

  private renderSelections(first: number, last: number) {
    let html = "";
    let cursors = 0;
    const selections = this.doc.selections;
    const low = this.doc.lineStart(first);
    const high = last + 1 < this.doc.lineCount ? this.doc.lineStart(last + 1) : this.doc.length;
    const origin = this.lines.getBoundingClientRect();
    for (const { anchor, head } of selections) {
      const from = Math.min(anchor, head);
      const to = Math.max(anchor, head);
      if (to < low || from > high) continue;
      if (++cursors > drawnCursors) break;
      if (from !== to) {
        const a = Math.max(this.doc.lineOf(from), first);
        const b = Math.min(this.doc.lineOf(to), last);
        for (let line = a; line <= b; line++) html += this.selectedLine(line, from, to, origin);
      }
      const line = this.doc.lineOf(head);
      if (line >= first && line <= last) {
        const { left, top } = this.caret(line, head - this.doc.lineStart(line));
        html += `<div class="agx-cursor" style="top:${top}px;left:${left}px"></div>`;
      }
    }
    this.overlay.innerHTML = html;
    this.showPosition();
  }

  /** The boxes over the part of a rendered line between two offsets. */
  private selectedLine(line: number, from: number, to: number, origin: DOMRect) {
    const entry = this.rendered.get(line);
    if (!entry) return "";
    const lineStart = this.doc.lineStart(line);
    const range = document.createRange();
    range.setStart(textNode(entry), Math.max(from - lineStart, 0));
    range.setEnd(textNode(entry), Math.min(to - lineStart, entry.text.length));
    let html = "";
    // The line break of a selected line shows as a short block.
    if (to - lineStart > entry.text.length) {
      const end = this.caret(line, entry.text.length);
      html += box(end.left, end.top, 8);
    }
    for (const rect of range.getClientRects()) {
      html += box(rect.left - origin.left, rect.top - origin.top, rect.width);
    }
    return html;
  }

  /** Reports the primary cursor's position to assistive technology. */
  private showPosition() {
    const { selections } = this.doc;
    const primary = selections[0];
    if (!primary) return;
    const line = this.doc.lineOf(primary.head);
    const column = primary.head - this.doc.lineStart(line);
    const cursors = selections.length > 1 ? `, ${selections.length} cursors` : "";
    this.status.textContent = `Line ${line + 1}, column ${column + 1}${cursors}`;
  }

  /** Where a column of a rendered line is drawn, relative to the text
   * layer, measured from the text itself. */
  protected caret(line: number, column: number) {
    const entry = this.rendered.get(line);
    const origin = this.lines.getBoundingClientRect();
    if (!entry) return { left: 0, top: this.top(line) };
    const box = entry.element.getBoundingClientRect();
    const node = textNode(entry);
    if (node.data.length === 0) return { left: 0, top: box.top - origin.top };
    const range = document.createRange();
    const at = Math.min(column, node.data.length);
    // Measure the character after the column, or the one before it at the
    // end, so that a column at a wrap point sits on the row it starts.
    if (at < node.data.length) {
      range.setStart(node, at);
      range.setEnd(node, at + 1);
      const rect = range.getClientRects()[0] ?? range.getBoundingClientRect();
      return { left: rect.left - origin.left, top: rect.top - origin.top };
    }
    range.setStart(node, at - 1);
    range.setEnd(node, at);
    const rects = range.getClientRects();
    const rect = rects[rects.length - 1] ?? range.getBoundingClientRect();
    return { left: rect.right - origin.left, top: rect.top - origin.top };
  }

  /** The document offset under a point. */
  protected offsetAt(clientX: number, clientY: number) {
    const origin = this.lines.getBoundingClientRect();
    const line = this.lineAtY(clientY - origin.top);
    const start = this.doc.lineStart(line);
    const entry = this.rendered.get(line);
    if (!entry) return start;
    const node = textNode(entry);
    const hit = caretFromPoint(clientX, clientY);
    if (hit && hit.node === node) return start + hit.offset;
    // Beside the text: the nearest column on the row under the point.
    const text = entry.text;
    let best = text.length;
    let distance = Infinity;
    for (let column = 0; column <= text.length; column++) {
      const { left, top } = this.caret(line, column);
      if (clientY - origin.top < top || clientY - origin.top >= top + lineHeight) continue;
      const d = Math.abs(left - (clientX - origin.left));
      if (d < distance) {
        distance = d;
        best = column;
      }
    }
    return start + best;
  }

  // ---------------------------------------------------------------------
  // Scrolling

  /** Scroll the primary cursor into view. */
  protected revealHead() {
    const primary = this.doc.selections[0];
    if (!primary) return;
    const top = this.top(this.doc.lineOf(primary.head));
    const { scrollTop, clientHeight } = this.scroller;
    if (top < scrollTop) this.scroller.scrollTop = top;
    else if (top + lineHeight > scrollTop + clientHeight) {
      this.scroller.scrollTop = top + lineHeight - clientHeight;
    }
  }

  /** Scroll so that a line is at the top. */
  scrollToLine(line: number) {
    this.scroller.scrollTop = this.top(line);
    this.render();
  }

  get scrollElement() {
    return this.scroller;
  }
}

export function append(parent: HTMLElement, tag: string, className: string) {
  const element = document.createElement(tag);
  element.className = className;
  parent.append(element);
  return element;
}

function textNode({ element }: RenderedLine) {
  return element.firstChild as Text;
}

/** Adds a range of a text, cut to its length, to a highlight. */
function addRange(groups: HighlightRanges, name: string, node: Text, start: number, end: number) {
  const from = Math.min(start, node.data.length);
  const to = Math.min(end, node.data.length);
  if (to <= from) return;
  let ranges = groups.get(name);
  if (!ranges) groups.set(name, (ranges = []));
  ranges.push(
    new StaticRange({ startContainer: node, startOffset: from, endContainer: node, endOffset: to }),
  );
}

function box(left: number, top: number, width: number) {
  return `<div class="agx-selection" style="top:${top}px;left:${left}px;width:${Math.max(width, 0)}px"></div>`;
}

/** The text position under a point, from whichever API the browser has. */
export function caretFromPoint(x: number, y: number): Caret | undefined {
  const withPosition = document as Document & {
    caretPositionFromPoint?(x: number, y: number): { offsetNode: Node; offset: number } | null;
    caretRangeFromPoint?(x: number, y: number): Range | null;
  };
  if (withPosition.caretPositionFromPoint) {
    const position = withPosition.caretPositionFromPoint(x, y);
    return position ? { node: position.offsetNode, offset: position.offset } : undefined;
  }
  const range = withPosition.caretRangeFromPoint?.(x, y);
  return range ? { node: range.startContainer, offset: range.startOffset } : undefined;
}
