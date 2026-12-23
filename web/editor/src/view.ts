// Editor input and language services. EditContext handles text where the
// browser supports it, with a hidden textarea elsewhere.
import { translate } from "@ag2o/playground/input_method";
import { Doc, type Selection } from "./core";
import { EditorViewport, append, caretFromPoint, lineHeight } from "./viewport";

export { wrapLimit, type Mark, type SemanticTokens } from "./viewport";

/** What the language server answers, in document offsets. */
export type Services = {
  hover?(offset: number): Promise<string | undefined>;
  definition?(offset: number): Promise<number | undefined>;
  completions?(prefix: string): readonly string[];
};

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

const EditContextClass = (globalThis as { EditContext?: new () => EditContextLike }).EditContext;

export class EditorView extends EditorViewport {
  readonly input: "editcontext" | "textarea";
  private readonly popup: HTMLElement;
  private readonly tooltip: HTMLElement;
  private readonly textarea?: HTMLTextAreaElement;
  private readonly context?: EditContextLike;
  private composing = false;
  /** Where the EditContext's text starts in the document. */
  private contextBase = 0;
  private dragAnchor?: number;
  private completion?: { prefix: string; items: readonly string[]; index: number };
  private hoverTimer = 0;

  constructor(
    root: HTMLElement,
    doc: Doc,
    private readonly changed: (doc: Doc) => void,
    private readonly services: Services = {},
  ) {
    super(root, doc);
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
    this.syncContext();
    this.render();
  }

  /** Replace the document, as when a file is opened. */
  open(doc: Doc) {
    this.closeCompletion();
    this.resetDocument(doc);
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
    this.updateDocument(doc);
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

  override render() {
    super.render();
    this.placeCompletion();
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

  /** Handles a key that moves in the open completion list, takes or closes it. */
  private completionKey(key: string): boolean {
    const { completion } = this;
    if (!completion) return false;
    const { length } = completion.items;
    switch (key) {
      case "ArrowDown":
        completion.index = (completion.index + 1) % length;
        this.placeCompletion();
        return true;
      case "ArrowUp":
        completion.index = (completion.index + length - 1) % length;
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
  }

  /** Moves every cursor to where `to` sends its head; `extend` keeps the anchors. */
  private moveHeads(extend: boolean, to: (head: number) => number): Doc {
    return this.doc.select(
      this.doc.selections.map(({ anchor, head }) => {
        const moved = to(head);
        return { anchor: extend ? anchor : moved, head: moved };
      }),
    );
  }

  private lineEnd(line: number): number {
    const { doc } = this;
    return line + 1 < doc.lineCount ? doc.lineStart(line + 1) - 1 : doc.length;
  }

  private keydown(event: KeyboardEvent) {
    if (event.isComposing || this.composing) return;
    this.hideHover();
    const command = event.metaKey || event.ctrlKey;
    const word = event.altKey || (event.ctrlKey && !event.metaKey);
    const { doc } = this;
    if (this.completionKey(event.key)) {
      event.preventDefault();
      return;
    }
    let next: Doc | undefined;
    switch (event.key) {
      case "ArrowLeft":
      case "ArrowRight": {
        const back = event.key === "ArrowLeft";
        next = word
          ? this.moveHeads(event.shiftKey, (head) => this.wordFrom(head, back))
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
        next = this.moveHeads(event.shiftKey, (head) => doc.lineStart(doc.lineOf(head)));
        break;
      case "End":
        next = this.moveHeads(event.shiftKey, (head) => this.lineEnd(doc.lineOf(head)));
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

  focus() {
    (this.textarea ?? this.root).focus();
  }

  /** The selections as the user sees them, for tests. */
  get selections(): Selection[] {
    return this.doc.selections;
  }
}
