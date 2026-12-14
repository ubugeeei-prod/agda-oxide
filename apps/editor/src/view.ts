// The editor's view. It renders only the visible lines, one text node per
// line, and colours them with the CSS Custom Highlight API instead of a span
// per token. Selections and cursors are drawn in a separate layer that never
// changes the text's layout. Input arrives through an EditContext where the
// browser has one, and through a hidden textarea elsewhere.
import { Doc, type Selection } from "./core";
import { lexLine, type Token } from "./lexer";

/** A diagnostic in document offsets. */
export type Mark = { from: number; to: number; severity: "error" | "warning"; message: string };

/** Semantic tokens of one revision, by line. */
export type SemanticTokens = { version: number; lines: Map<number, Token[]> };

const lineHeight = 22;
const margin = 8;
const drawnCursors = 2000;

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

  constructor(
    readonly root: HTMLElement,
    doc: Doc,
    private readonly changed: (doc: Doc) => void,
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
      textarea.setAttribute("aria-hidden", "true");
      textarea.tabIndex = -1;
      textarea.autocapitalize = "off";
      textarea.spellcheck = false;
      this.textarea = textarea;
      root.addEventListener("focus", () => textarea.focus());
      textarea.addEventListener("compositionstart", () => (this.composing = true));
      textarea.addEventListener("compositionend", (event) => {
        this.composing = false;
        textarea.value = "";
        if (event.data) this.apply(this.doc.type(event.data));
      });
      textarea.addEventListener("input", (event) => {
        const { inputType, data } = event as InputEvent;
        if (this.composing || inputType !== "insertText" || !data) return;
        textarea.value = "";
        this.apply(this.doc.type(data));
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
    this.scroller.addEventListener("scroll", () => this.schedule());
    this.scroller.addEventListener("mousedown", (event) => this.mousedown(event));
    window.addEventListener("mousemove", (event) => this.drag(event));
    window.addEventListener("mouseup", () => (this.dragAnchor = undefined));
    new ResizeObserver(() => this.schedule()).observe(this.scroller);
    this.syncContext();
    this.render();
  }

  /** Replace the document, as when a file is opened. */
  open(doc: Doc) {
    this.doc = doc;
    this.revision++;
    this.semantic = undefined;
    this.marks = [];
    this.rendered.forEach(({ element }) => element.remove());
    this.rendered.clear();
    this.scroller.scrollTop = 0;
    this.syncContext();
    this.render();
  }

  apply(doc: Doc) {
    if (doc === this.doc) return;
    this.doc = doc;
    this.revision++;
    if (!this.composing) this.syncContext();
    this.revealHead();
    this.schedule();
    this.changed(doc);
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

  /** Render the visible lines, their highlights and the selection layer. */
  render() {
    const { doc } = this;
    const lineCount = doc.lineCount;
    this.spacer.style.height = `${lineCount * lineHeight}px`;
    const top = this.scroller.scrollTop;
    const height = this.scroller.clientHeight || 600;
    const first = Math.max(0, Math.floor(top / lineHeight) - margin);
    const last = Math.min(lineCount - 1, Math.ceil((top + height) / lineHeight) + margin);
    const texts = doc.lines(first, last);
    const visible = new Map<number, { element: HTMLElement; text: string }>();
    for (let line = first; line <= last; line++) {
      const text = texts[line - first] ?? "";
      let entry = this.rendered.get(line);
      if (!entry) {
        const element = document.createElement("div");
        element.className = "agx-line";
        element.style.top = `${line * lineHeight}px`;
        element.dataset.line = String(line);
        element.append(document.createTextNode(text));
        this.lines.append(element);
        entry = { element, text };
      } else if (entry.text !== text) {
        (entry.element.firstChild as Text).data = text;
        entry.text = text;
      }
      visible.set(line, entry);
    }
    for (const [line, { element }] of this.rendered) {
      if (!visible.has(line)) element.remove();
    }
    this.rendered = visible;
    this.renderGutter(first, last);
    this.renderHighlights(first, last);
    this.renderSelections(first, last);
  }

  private renderGutter(first: number, last: number) {
    let html = "";
    for (let line = first; line <= last; line++) {
      html += `<div style="top:${line * lineHeight}px">${line + 1}</div>`;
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
    for (const { anchor, head } of selections) {
      const from = Math.min(anchor, head);
      const to = Math.max(anchor, head);
      if (to < low || from > high) continue;
      if (++cursors > drawnCursors) break;
      if (from !== to) {
        const a = Math.max(this.doc.lineOf(from), first);
        const b = Math.min(this.doc.lineOf(to), last);
        for (let line = a; line <= b; line++) {
          const start = this.doc.lineStart(line);
          const left = this.x(line, Math.max(from - start, 0));
          const right =
            to - start <= (this.rendered.get(line)?.text.length ?? 0)
              ? this.x(line, to - start)
              : this.x(line, this.rendered.get(line)?.text.length ?? 0) + 8;
          html += `<div class="agx-selection" style="top:${line * lineHeight}px;left:${left}px;width:${Math.max(right - left, 0)}px"></div>`;
        }
      }
      const line = this.doc.lineOf(head);
      if (line >= first && line <= last) {
        const left = this.x(line, head - this.doc.lineStart(line));
        html += `<div class="agx-cursor" style="top:${line * lineHeight}px;left:${left}px"></div>`;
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

  /** The horizontal position of a column in a rendered line, measured from
   * the text itself. */
  private x(line: number, column: number) {
    const entry = this.rendered.get(line);
    if (!entry || column <= 0) return 0;
    const node = entry.element.firstChild as Text;
    const range = document.createRange();
    range.setStart(node, Math.min(column, node.data.length));
    range.collapse(true);
    const rect = range.getBoundingClientRect();
    return rect.left - entry.element.getBoundingClientRect().left;
  }

  /** The document offset under a point. */
  private offsetAt(clientX: number, clientY: number) {
    const box = this.lines.getBoundingClientRect();
    const line = Math.max(
      0,
      Math.min(this.doc.lineCount - 1, Math.floor((clientY - box.top) / lineHeight)),
    );
    const entry = this.rendered.get(line);
    const start = this.doc.lineStart(line);
    if (!entry) return start;
    const text = entry.text;
    // Binary search on measured positions: lines are monospaced but may hold
    // wide characters.
    let lo = 0;
    let hi = text.length;
    const target = clientX - entry.element.getBoundingClientRect().left;
    while (lo < hi) {
      const mid = (lo + hi) >> 1;
      const middle = (this.x(line, mid) + this.x(line, mid + 1)) / 2;
      if (middle < target) lo = mid + 1;
      else hi = mid;
    }
    return start + lo;
  }

  private mousedown(event: MouseEvent) {
    if (event.button !== 0) return;
    event.preventDefault();
    (this.textarea ?? this.root).focus();
    const offset = this.offsetAt(event.clientX, event.clientY);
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

  private keydown(event: KeyboardEvent) {
    if (event.isComposing || this.composing) return;
    const command = event.metaKey || event.ctrlKey;
    const { doc } = this;
    let next: Doc | undefined;
    switch (event.key) {
      case "ArrowLeft":
      case "ArrowRight":
        next = doc.moveHorizontal(event.key === "ArrowLeft", event.shiftKey);
        break;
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
        next = doc.backspace();
        break;
      case "Delete":
        next = doc.deleteForward();
        break;
      case "Enter":
        next = doc.type("\n");
        break;
      case "Tab":
        next = doc.type("  ");
        break;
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
        }
    }
    if (next) {
      event.preventDefault();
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
      this.textarea.style.top = `${line * lineHeight - this.scroller.scrollTop}px`;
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
    }
    this.apply(next);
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
    const bounds: DOMRect[] = [];
    for (let i = event.rangeStart; i < event.rangeEnd; i++) {
      const offset = this.contextBase + i;
      const line = this.doc.lineOf(offset);
      const entry = this.rendered.get(line);
      const box = entry?.element.getBoundingClientRect();
      const left = this.x(line, offset - this.doc.lineStart(line));
      const right = this.x(line, offset - this.doc.lineStart(line) + 1);
      bounds.push(new DOMRect((box?.left ?? 0) + left, box?.top ?? 0, right - left, lineHeight));
    }
    this.context.updateCharacterBounds(event.rangeStart, bounds);
  }

  /** Scroll the primary cursor into view. */
  private revealHead() {
    const primary = this.doc.selections[0];
    if (!primary) return;
    const top = this.doc.lineOf(primary.head) * lineHeight;
    const { scrollTop, clientHeight } = this.scroller;
    if (top < scrollTop) this.scroller.scrollTop = top;
    else if (top + lineHeight > scrollTop + clientHeight) {
      this.scroller.scrollTop = top + lineHeight - clientHeight;
    }
  }

  /** Scroll so that a line is at the top. */
  scrollToLine(line: number) {
    this.scroller.scrollTop = line * lineHeight;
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
