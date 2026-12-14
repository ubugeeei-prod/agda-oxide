// The editor's view. It renders only the visible lines, one text node per
// line, and colours them with the CSS Custom Highlight API instead of a span
// per token. Selections and cursors are drawn in a separate layer that never
// changes the text's layout. Input arrives through an EditContext where the
// browser has one, and through a hidden textarea elsewhere.
import { translate } from "@ag2o/playground/input_method";
import { Doc, type Selection } from "./core";
import { lexLine, type Token } from "./lexer";

/** A diagnostic in document offsets. */
export type Mark = { from: number; to: number; severity: "error" | "warning"; message: string };

/** Semantic tokens of one revision, by line. */
export type SemanticTokens = { version: number; lines: Map<number, Token[]> };

/** What the language server answers, in document offsets. */
export type Services = {
  hover?(offset: number): Promise<string | undefined>;
  definition?(offset: number): Promise<number | undefined>;
  completions?(prefix: string): readonly string[];
};

const lineHeight = 22;
const margin = 8;
const drawnCursors = 2000;
const gutterWidth = 72;
/** Wrapping measures every line on each change, so it stops at this size. */
export const wrapLimit = 20_000;

// Agda splits names only at whitespace and these characters.
const nameCharacter = /[^\s.;{}()@"⦃⦄]/;

type EditContextLike = EventTarget & {
  readonly text: string;
  updateText(start: number, end: number, text: string): void;
  updateSelection(start: number, end: number): void;
  updateControlBounds(bounds: DOMRect): void;
  updateSelectionBounds(bounds: DOMRect): void;
  updateCharacterBounds(start: number, bounds: DOMRect[]): void;
};
type TextUpdate = Event & {
  updateRangeStart: number;
  updateRangeEnd: number;
  text: string;
  selectionStart: number;
  selectionEnd: number;
};
type FormatUpdate = Event & {
  getTextFormats(): { rangeStart: number; rangeEnd: number }[];
};
type BoundsUpdate = Event & { rangeStart: number; rangeEnd: number };
type Caret = { node: Node; offset: number };

const EditContextClass = (globalThis as { EditContext?: new () => EditContextLike }).EditContext;

export class EditorView {
  doc: Doc;
  /** Counts every change of the document, including opening another one;
   * the checker and the semantic tokens name revisions by it. */
  revision = 0;
  readonly input: "editcontext" | "textarea";
  private readonly scroller: HTMLElement;
  private readonly spacer: HTMLElement;
  private readonly gutter: HTMLElement;
  private readonly lines: HTMLElement;
  private readonly overlay: HTMLElement;
  private readonly status: HTMLElement;
  private readonly popup: HTMLElement;
  private readonly tooltip: HTMLElement;
  private readonly textarea?: HTMLTextAreaElement;
  private readonly context?: EditContextLike;
  /** The rendered lines, by line number, with the text each shows. */
  private rendered = new Map<number, { element: HTMLElement; text: string }>();
  private frame = 0;
  private composing = false;
  private composition?: { from: number; to: number };
  /** Where the EditContext's text starts in the document. */
  private contextBase = 0;
  private dragAnchor?: number;
  private marks: Mark[] = [];
  private semantic?: SemanticTokens;
  /** When wrapping, the visual rows before each line and the row width. */
  private wrapped?: { rows: Int32Array; columns: number; width: number };
  private completion?: { prefix: string; items: readonly string[]; index: number };
  private hoverTimer = 0;

  constructor(
    readonly root: HTMLElement,
    doc: Doc,
    private readonly changed: (doc: Doc) => void,
    private readonly services: Services = {},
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
    this.popup = append(root, "ul", "agx-completion");
    this.popup.setAttribute("role", "listbox");
    this.popup.setAttribute("aria-label", "Completions");
    this.popup.hidden = true;
    this.tooltip = append(root, "div", "agx-hover");
    this.tooltip.setAttribute("role", "tooltip");
    this.tooltip.hidden = true;

    if (EditContextClass) {
      this.input = "editcontext";
      this.context = new EditContextClass();
      (root as HTMLElement & { editContext: EditContextLike }).editContext = this.context;
      this.context.addEventListener("textupdate", (event) => this.textUpdate(event as TextUpdate));
      this.context.addEventListener("textformatupdate", (event) =>
        this.formatUpdate(event as FormatUpdate),
      );
      this.context.addEventListener("characterboundsupdate", (event) =>
        this.boundsUpdate(event as BoundsUpdate),
      );
      this.context.addEventListener("compositionstart", () => (this.composing = true));
      this.context.addEventListener("compositionend", () => {
        this.composing = false;
        this.composition = undefined;
        this.syncContext();
        this.schedule();
      });
    } else {
      this.input = "textarea";
      const textarea = append(root, "textarea", "agx-input") as HTMLTextAreaElement;
      // The textarea holds the focus, so it is the textbox that assistive
      // technology sees; the editor element becomes a plain group.
      textarea.setAttribute("aria-label", root.getAttribute("aria-label") ?? "Editor input");
      textarea.setAttribute("aria-multiline", "true");
      root.setAttribute("role", "group");
      root.removeAttribute("aria-multiline");
      textarea.autocapitalize = "off";
      textarea.spellcheck = false;
      this.textarea = textarea;
      root.addEventListener("focus", () => textarea.focus());
      textarea.addEventListener("compositionstart", () => (this.composing = true));
      textarea.addEventListener("compositionend", (event) => {
        this.composing = false;
        textarea.value = "";
        if (event.data) this.typed(this.doc.type(event.data));
      });
      textarea.addEventListener("input", (event) => {
        const { inputType, data } = event as InputEvent;
        if (this.composing || inputType !== "insertText" || !data) return;
        textarea.value = "";
        this.typed(this.doc.type(data));
      });
    }

    const keys = this.textarea ?? root;
    keys.addEventListener("keydown", (event) => this.keydown(event as KeyboardEvent));
    keys.addEventListener("paste", (event) => {
      const text = (event as ClipboardEvent).clipboardData?.getData("text/plain");
      event.preventDefault();
      if (text) this.apply(this.doc.type(text));
    });
    keys.addEventListener("copy", (event) => this.copy(event as ClipboardEvent, false));
    keys.addEventListener("cut", (event) => this.copy(event as ClipboardEvent, true));
    this.scroller.addEventListener("scroll", () => {
      this.hideHover();
      this.schedule();
    });
    this.scroller.addEventListener("mousedown", (event) => this.mousedown(event));
    this.scroller.addEventListener("mousemove", (event) => this.hoverAfterPause(event));
    this.scroller.addEventListener("mouseleave", () => this.hideHover());
    window.addEventListener("mousemove", (event) => this.drag(event));
    window.addEventListener("mouseup", () => (this.dragAnchor = undefined));
    new ResizeObserver(() => {
      if (this.wrapped) this.measureRows();
      this.schedule();
    }).observe(this.scroller);
    this.syncContext();
    this.render();
  }

  /** Replace the document, as when a file is opened. */
  open(doc: Doc) {
    this.doc = doc;
    this.revision++;
    this.semantic = undefined;
    this.marks = [];
    this.closeCompletion();
    if (this.wrapped && doc.lineCount > wrapLimit) this.wrapped = undefined;
    if (this.wrapped) this.measureRows();
    this.clearLines();
    this.scroller.scrollTop = 0;
    this.syncContext();
    this.render();
  }

  /** A read-only view accepts selections and refuses edits. */
  readOnly = false;

  apply(doc: Doc) {
    if (doc === this.doc) return;
    // Every edit, undo and redo advances the core's version; a selection
    // does not.
    if (this.readOnly && doc.version !== this.doc.version) return;
    this.doc = doc;
    this.revision++;
    if (this.wrapped) this.measureRows();
    if (!this.composing) this.syncContext();
    this.revealHead();
    this.schedule();
    this.changed(doc);
  }

  /** Apply typed text, then offer completions for the word it ends. */
  private typed(doc: Doc) {
    this.apply(doc);
    this.offerCompletion(false);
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

  private top(line: number) {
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
    const visible = new Map<number, { element: HTMLElement; text: string }>();
    for (let line = first; line <= last; line++) {
      const text = texts[line - first] ?? "";
      let entry = this.rendered.get(line);
      if (!entry) {
        const element = document.createElement("div");
        element.className = "agx-line";
        element.dataset.line = String(line);
        element.append(document.createTextNode(text));
        this.lines.append(element);
        entry = { element, text };
      } else if (entry.text !== text) {
        (entry.element.firstChild as Text).data = text;
        entry.text = text;
      }
      entry.element.style.top = `${this.top(line)}px`;
      entry.element.style.width = this.wrapped ? `${this.wrapped.width}px` : "";
      visible.set(line, entry);
    }
    for (const [line, { element }] of this.rendered) {
      if (!visible.has(line)) element.remove();
    }
    this.rendered = visible;
    this.renderGutter(first, last);
    this.renderHighlights(first, last);
    this.renderSelections(first, last);
    this.placeCompletion();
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
    const groups = new Map<string, StaticRange[]>();
    const add = (type: string, node: Text, start: number, end: number) => {
      const length = node.data.length;
      const from = Math.min(start, length);
      const to = Math.min(end, length);
      if (to <= from) return;
      let ranges = groups.get(type);
      if (!ranges) groups.set(type, (ranges = []));
      ranges.push(
        new StaticRange({
          startContainer: node,
          startOffset: from,
          endContainer: node,
          endOffset: to,
        }),
      );
    };
    const semantic = this.semantic?.version === this.revision ? this.semantic : undefined;
    let inComment = semantic ? false : this.commentStateBefore(first);
    for (let line = first; line <= last; line++) {
      const entry = this.rendered.get(line);
      if (!entry) continue;
      const node = entry.element.firstChild as Text;
      let tokens: Token[];
      if (semantic) tokens = semantic.lines.get(line) ?? [];
      else ({ tokens, inComment } = lexLine(entry.text, inComment));
      for (const { start, length, type } of tokens) add(`agx-${type}`, node, start, start + length);
    }
    const marked = (from: number, to: number, type: string) => {
      const a = this.doc.lineOf(from);
      const b = this.doc.lineOf(to);
      for (let line = Math.max(a, first); line <= Math.min(b, last); line++) {
        const entry = this.rendered.get(line);
        if (!entry) continue;
        const start = this.doc.lineStart(line);
        const lo = line === a ? from - start : 0;
        const hi = line === b ? Math.max(to - start, lo + 1) : entry.text.length;
        add(type, entry.element.firstChild as Text, lo, hi);
      }
    };
    for (const mark of this.marks) marked(mark.from, mark.to, `agx-${mark.severity}`);
    if (this.composition) marked(this.composition.from, this.composition.to, "agx-composition");
    for (const name of highlights.keys()) {
      if (name.startsWith("agx-") && !groups.has(name)) highlights.delete(name);
    }
    for (const [name, ranges] of groups) highlights.set(name, new HighlightClass(...ranges));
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
        for (let line = a; line <= b; line++) {
          const entry = this.rendered.get(line);
          if (!entry) continue;
          const start = this.doc.lineStart(line);
          const lo = Math.max(from - start, 0);
          const hi = Math.min(to - start, entry.text.length);
          const node = entry.element.firstChild as Text;
          const range = document.createRange();
          range.setStart(node, lo);
          range.setEnd(node, hi);
          const rects = [...range.getClientRects()];
          // The line break of a selected line shows as a short block.
          const breakSelected = to - start > entry.text.length;
          if (breakSelected) {
            const end = this.caret(line, entry.text.length);
            html += box(end.left, end.top, 8);
          }
          for (const rect of rects) {
            html += box(rect.left - origin.left, rect.top - origin.top, rect.width);
          }
        }
      }
      const line = this.doc.lineOf(head);
      if (line >= first && line <= last) {
        const { left, top } = this.caret(line, head - this.doc.lineStart(line));
        html += `<div class="agx-cursor" style="top:${top}px;left:${left}px"></div>`;
      }
    }
    this.overlay.innerHTML = html;
    const primary = selections[0];
    if (primary) {
      const line = this.doc.lineOf(primary.head);
      this.status.textContent = `Line ${line + 1}, column ${primary.head - this.doc.lineStart(line) + 1}${
        selections.length > 1 ? `, ${selections.length} cursors` : ""
      }`;
    }
  }

  /** Where a column of a rendered line is drawn, relative to the text
   * layer, measured from the text itself. */
  private caret(line: number, column: number) {
    const entry = this.rendered.get(line);
    const origin = this.lines.getBoundingClientRect();
    if (!entry) return { left: 0, top: this.top(line) };
    const box = entry.element.getBoundingClientRect();
    const node = entry.element.firstChild as Text;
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
  private offsetAt(clientX: number, clientY: number) {
    const origin = this.lines.getBoundingClientRect();
    const line = this.lineAtY(clientY - origin.top);
    const start = this.doc.lineStart(line);
    const entry = this.rendered.get(line);
    if (!entry) return start;
    const node = entry.element.firstChild as Text;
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
  // Pointer

  private mousedown(event: MouseEvent) {
    if (event.button !== 0) return;
    event.preventDefault();
    this.closeCompletion();
    this.hideHover();
    (this.textarea ?? this.root).focus();
    const offset = this.offsetAt(event.clientX, event.clientY);
    if ((event.metaKey || event.ctrlKey) && !event.altKey) {
      void this.goToDefinition(offset);
      return;
    }
    if (event.altKey) {
      this.apply(this.doc.select([...this.doc.selections, { anchor: offset, head: offset }]));
    } else if (event.shiftKey) {
      const primary = this.doc.selections[0];
      this.apply(this.doc.select([{ anchor: primary?.anchor ?? offset, head: offset }]));
    } else {
      this.apply(this.doc.select([{ anchor: offset, head: offset }]));
    }
    this.dragAnchor = event.altKey ? undefined : (this.doc.selections[0]?.anchor ?? offset);
  }

  private drag(event: MouseEvent) {
    if (this.dragAnchor === undefined || !(event.buttons & 1)) return;
    const head = this.offsetAt(event.clientX, event.clientY);
    this.apply(this.doc.select([{ anchor: this.dragAnchor, head }]));
  }

  // ---------------------------------------------------------------------
  // Hover and definition

  private hoverAfterPause(event: MouseEvent) {
    window.clearTimeout(this.hoverTimer);
    if (!this.services.hover || event.buttons) return;
    const { clientX, clientY } = event;
    this.hoverTimer = window.setTimeout(() => void this.hoverAt(clientX, clientY), 350);
  }

  private async hoverAt(clientX: number, clientY: number) {
    const hit = caretFromPoint(clientX, clientY);
    const line = hit && (hit.node.parentElement?.dataset.line ?? undefined);
    if (!hit || line === undefined) return this.hideHover();
    const offset = this.doc.lineStart(Number(line)) + hit.offset;
    const revision = this.revision;
    const text = await this.services.hover?.(offset);
    if (!text || revision !== this.revision) return this.hideHover();
    const box = this.root.getBoundingClientRect();
    this.tooltip.textContent = text;
    this.tooltip.style.left = `${clientX - box.left + 8}px`;
    this.tooltip.style.top = `${clientY - box.top + 16}px`;
    this.tooltip.hidden = false;
  }

  private hideHover() {
    window.clearTimeout(this.hoverTimer);
    this.tooltip.hidden = true;
  }

  /** Move the cursor to the definition of the name at an offset, when it is
   * in this document. */
  async goToDefinition(offset: number) {
    const target = await this.services.definition?.(offset);
    if (target === undefined) return;
    this.apply(this.doc.select([{ anchor: target, head: target }]));
  }

  // ---------------------------------------------------------------------
  // Completion

  /** Offer the names that complete the word before the cursor. `asked`
   * opens the list even for an empty word. */
  private offerCompletion(asked: boolean) {
    const selections = this.doc.selections;
    const primary = selections[0];
    if (!this.services.completions || selections.length !== 1 || !primary)
      return this.closeCompletion();
    if (primary.anchor !== primary.head) return this.closeCompletion();
    const line = this.doc.lineOf(primary.head);
    const before = this.doc.read(this.doc.lineStart(line), primary.head);
    let start = before.length;
    while (start > 0 && nameCharacter.test(before[start - 1])) start--;
    const prefix = before.slice(start);
    if ((!prefix && !asked) || before[start - 1] === "\\") return this.closeCompletion();
    const items = this.services.completions(prefix).filter((name) => name !== prefix);
    if (items.length === 0) return this.closeCompletion();
    this.completion = { prefix, items: items.slice(0, 50), index: 0 };
    this.placeCompletion();
  }

  private placeCompletion() {
    const completion = this.completion;
    const primary = this.doc.selections[0];
    if (!completion || !primary) {
      this.popup.hidden = true;
      return;
    }
    const line = this.doc.lineOf(primary.head);
    const { left, top } = this.caret(line, primary.head - this.doc.lineStart(line));
    const box = this.root.getBoundingClientRect();
    const origin = this.lines.getBoundingClientRect();
    this.popup.style.left = `${origin.left - box.left + left}px`;
    this.popup.style.top = `${origin.top - box.top + top + lineHeight}px`;
    this.popup.innerHTML = "";
    completion.items.forEach((name, index) => {
      const item = document.createElement("li");
      item.setAttribute("role", "option");
      item.setAttribute("aria-selected", String(index === completion.index));
      item.textContent = name;
      item.addEventListener("mousedown", (event) => {
        event.preventDefault();
        completion.index = index;
        this.acceptCompletion();
      });
      this.popup.append(item);
    });
    this.popup.hidden = false;
  }

  private acceptCompletion() {
    const completion = this.completion;
    const primary = this.doc.selections[0];
    this.closeCompletion();
    if (!completion || !primary) return;
    const name = completion.items[completion.index];
    const from = primary.head - completion.prefix.length;
    this.apply(this.doc.select([{ anchor: from, head: primary.head }]).typeApart(name));
  }

  private closeCompletion() {
    this.completion = undefined;
    this.popup.hidden = true;
  }

  // ---------------------------------------------------------------------
  // Keys

  /** The offset one word before or after `offset`, as Agda splits names. */
  private wordFrom(offset: number, back: boolean) {
    const line = this.doc.lineOf(offset);
    const start = this.doc.lineStart(line);
    const text = this.doc.lines(line, line)[0] ?? "";
    let column = offset - start;
    if (back ? column === 0 : column === text.length) {
      return back ? Math.max(0, offset - 1) : Math.min(this.doc.length, offset + 1);
    }
    const at = (c: number) => text[back ? c - 1 : c] ?? "";
    const step = back ? -1 : 1;
    const inside = (c: number) => (back ? c > 0 : c < text.length);
    while (inside(column) && /\s/.test(at(column))) column += step;
    if (inside(column) && nameCharacter.test(at(column))) {
      while (inside(column) && nameCharacter.test(at(column))) column += step;
    } else if (inside(column)) {
      column += step;
    }
    return start + column;
  }

  /** Replace `\abbreviation` before the cursor by its symbol, as Agda's
   * input method does. Its own history entry lets undo restore the
   * abbreviation. */
  private translateAbbreviation(after: string) {
    const selections = this.doc.selections;
    const primary = selections[0];
    if (selections.length !== 1 || !primary || primary.anchor !== primary.head) return false;
    const line = this.doc.lineOf(primary.head);
    const translation = translate(this.doc.read(this.doc.lineStart(line), primary.head));
    if (!translation) return false;
    const from = primary.head - translation.length;
    this.apply(
      this.doc.select([{ anchor: from, head: primary.head }]).typeApart(translation.symbol + after),
    );
    return true;
  }

  private keydown(event: KeyboardEvent) {
    if (event.isComposing || this.composing) return;
    this.hideHover();
    const command = event.metaKey || event.ctrlKey;
    const word = event.altKey || (event.ctrlKey && !event.metaKey);
    const { doc } = this;
    if (this.completion) {
      const completion = this.completion;
      const handled = (() => {
        switch (event.key) {
          case "ArrowDown":
            completion.index = (completion.index + 1) % completion.items.length;
            this.placeCompletion();
            return true;
          case "ArrowUp":
            completion.index =
              (completion.index + completion.items.length - 1) % completion.items.length;
            this.placeCompletion();
            return true;
          case "Enter":
          case "Tab":
            this.acceptCompletion();
            return true;
          case "Escape":
            this.closeCompletion();
            return true;
          default:
            return false;
        }
      })();
      if (handled) {
        event.preventDefault();
        return;
      }
    }
    let next: Doc | undefined;
    switch (event.key) {
      case "ArrowLeft":
      case "ArrowRight": {
        const back = event.key === "ArrowLeft";
        next = word
          ? doc.select(
              doc.selections.map(({ anchor, head }) => {
                const to = this.wordFrom(head, back);
                return { anchor: event.shiftKey ? anchor : to, head: to };
              }),
            )
          : doc.moveHorizontal(back, event.shiftKey);
        break;
      }
      case "ArrowUp":
      case "ArrowDown": {
        const up = event.key === "ArrowUp";
        if (command && event.altKey) {
          // Add a cursor on the line above or below every cursor.
          next = doc.select([...doc.selections, ...doc.moveVertical(up, false).selections]);
        } else {
          next = doc.moveVertical(up, event.shiftKey);
        }
        break;
      }
      case "Home":
      case "End":
        next = doc.select(
          doc.selections.map(({ anchor, head }) => {
            const line = doc.lineOf(head);
            const to =
              event.key === "Home"
                ? doc.lineStart(line)
                : line + 1 < doc.lineCount
                  ? doc.lineStart(line + 1) - 1
                  : doc.length;
            return { anchor: event.shiftKey ? anchor : to, head: to };
          }),
        );
        break;
      case "Backspace":
        next = word
          ? doc
              .select(
                doc.selections.map(({ anchor, head }) =>
                  anchor === head ? { anchor: this.wordFrom(head, true), head } : { anchor, head },
                ),
              )
              .backspace()
          : doc.backspace();
        break;
      case "Delete":
        next = doc.deleteForward();
        break;
      case "Enter":
        next = doc.type("\n");
        break;
      case " ":
        if (!command && this.translateAbbreviation(" ")) {
          event.preventDefault();
          return;
        }
        if (event.ctrlKey) {
          event.preventDefault();
          this.offerCompletion(true);
          return;
        }
        break;
      case "Tab":
        if (this.translateAbbreviation("")) {
          event.preventDefault();
          return;
        }
        next = doc.type("  ");
        break;
      case "F12": {
        const primary = doc.selections[0];
        if (primary) void this.goToDefinition(primary.head);
        event.preventDefault();
        return;
      }
      case "Escape":
        next = doc.selections.length > 1 ? doc.select(doc.selections.slice(0, 1)) : undefined;
        break;
      default:
        if (command && event.key.toLowerCase() === "z") {
          next = event.shiftKey ? doc.redo() : doc.undo();
        } else if (command && event.key.toLowerCase() === "y") {
          next = doc.redo();
        } else if (command && event.key.toLowerCase() === "a") {
          next = doc.select([{ anchor: 0, head: doc.length }]);
        } else if (event.altKey && event.key.toLowerCase() === "z") {
          this.setWrap(!this.wrapping);
          event.preventDefault();
          return;
        }
    }
    if (next) {
      event.preventDefault();
      this.closeCompletion();
      this.apply(next);
    }
  }

  private copy(event: ClipboardEvent, cut: boolean) {
    const text = this.doc.selections
      .filter(({ anchor, head }) => anchor !== head)
      .map(({ anchor, head }) => this.doc.read(Math.min(anchor, head), Math.max(anchor, head)))
      .join("\n");
    if (!text) return;
    event.clipboardData?.setData("text/plain", text);
    event.preventDefault();
    if (cut) this.apply(this.doc.backspace());
  }

  // ---------------------------------------------------------------------
  // EditContext

  // The EditContext holds the lines of the primary selection, so that the
  // input method sees the surrounding text without a copy of the document.
  private syncContext() {
    const primary = this.doc.selections[0];
    if (!primary) return;
    const from = Math.min(primary.anchor, primary.head);
    const to = Math.max(primary.anchor, primary.head);
    const first = this.doc.lineOf(from);
    const last = this.doc.lineOf(to);
    this.contextBase = this.doc.lineStart(first);
    const end = last + 1 < this.doc.lineCount ? this.doc.lineStart(last + 1) - 1 : this.doc.length;
    const text = this.doc.read(this.contextBase, end);
    if (this.context) {
      this.context.updateText(0, this.context.text.length, text);
      this.context.updateSelection(
        primary.anchor - this.contextBase,
        primary.head - this.contextBase,
      );
      this.context.updateControlBounds(this.root.getBoundingClientRect());
      const caret = this.overlay.querySelector(".agx-cursor");
      if (caret) this.context.updateSelectionBounds(caret.getBoundingClientRect());
    } else if (this.textarea) {
      const line = this.doc.lineOf(primary.head);
      this.textarea.style.top = `${this.top(line) - this.scroller.scrollTop}px`;
    }
  }

  private textUpdate(event: TextUpdate) {
    const from = this.contextBase + event.updateRangeStart;
    const to = this.contextBase + event.updateRangeEnd;
    const selections = this.doc.selections;
    const primary = selections[0];
    const covers =
      primary &&
      Math.min(primary.anchor, primary.head) === from &&
      Math.max(primary.anchor, primary.head) === to;
    // Several cursors receive what was typed at the primary one; a
    // composition or a correction elsewhere replaces its own range.
    const base =
      selections.length > 1 && covers ? this.doc : this.doc.select([{ anchor: from, head: to }]);
    let next = base.type(event.text);
    if (this.composing) {
      this.composition = { from, to: from + event.text.length };
      const caret = this.contextBase + event.selectionEnd;
      if (selections.length <= 1) next = next.select([{ anchor: caret, head: caret }]);
      this.apply(next);
    } else {
      this.typed(next);
    }
  }

  private formatUpdate(event: FormatUpdate) {
    const formats = event.getTextFormats();
    if (formats.length === 0) return;
    const from = Math.min(...formats.map((format) => format.rangeStart));
    const to = Math.max(...formats.map((format) => format.rangeEnd));
    this.composition = { from: this.contextBase + from, to: this.contextBase + to };
    this.schedule();
  }

  private boundsUpdate(event: BoundsUpdate) {
    if (!this.context) return;
    const origin = this.lines.getBoundingClientRect();
    const bounds: DOMRect[] = [];
    for (let i = event.rangeStart; i < event.rangeEnd; i++) {
      const offset = this.contextBase + i;
      const line = this.doc.lineOf(offset);
      const column = offset - this.doc.lineStart(line);
      const a = this.caret(line, column);
      const b = this.caret(line, column + 1);
      bounds.push(
        new DOMRect(
          origin.left + a.left,
          origin.top + a.top,
          Math.max(b.left - a.left, 0),
          lineHeight,
        ),
      );
    }
    this.context.updateCharacterBounds(event.rangeStart, bounds);
  }

  // ---------------------------------------------------------------------
  // Scrolling

  /** Scroll the primary cursor into view. */
  private revealHead() {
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

  focus() {
    (this.textarea ?? this.root).focus();
  }

  /** The selections as the user sees them, for tests. */
  get selections(): Selection[] {
    return this.doc.selections;
  }
}

function append(parent: HTMLElement, tag: string, className: string) {
  const element = document.createElement(tag);
  element.className = className;
  parent.append(element);
  return element;
}

function box(left: number, top: number, width: number) {
  return `<div class="agx-selection" style="top:${top}px;left:${left}px;width:${Math.max(width, 0)}px"></div>`;
}

/** The text position under a point, from whichever API the browser has. */
function caretFromPoint(x: number, y: number): Caret | undefined {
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
