// The Unicode input method in the editor. Typing the leader starts an
// abbreviation, which stays underlined with a preview of its symbol while
// typing can extend it. It becomes its symbol as soon as no longer
// abbreviation matches, when a character ends it, on Tab, or when the
// cursor leaves it. Completion lists the abbreviations that extend it, a
// hover tells how to type the symbol under the cursor, and a picker inserts
// any symbol by name.

import * as vscode from "vscode";
import {
  completionEntries,
  howToType,
  makeTable,
  merge,
  mistyped,
  step,
  type Table,
  type,
} from "./abbreviations";
import bundled from "../abbreviations.json";
import { inputSettings, oneCodePoint, type InputSettings } from "./settings";

const completionLimit = 400;

type Pending = { document: vscode.TextDocument; start: number; abbreviation: string };

export function bundledTable(leader: string): Table {
  return makeTable(leader, bundled.abbreviations, bundled.candidates);
}

export class InputMethod implements vscode.Disposable {
  private table: Table;
  private settings: InputSettings;
  private pending: Pending | undefined;
  private applying = 0;
  private readonly disposables: vscode.Disposable[] = [];
  // The pending abbreviation: a dotted link-coloured underline, and its
  // symbol in a chip styled like an inlay hint. Decoration CSS may name
  // the theme's variables.
  private readonly underline = vscode.window.createTextEditorDecorationType({
    textDecoration:
      "underline dotted var(--vscode-textLink-foreground); text-underline-offset: 3px",
    after: {
      color: new vscode.ThemeColor("editorInlayHint.foreground"),
      backgroundColor: new vscode.ThemeColor("editorInlayHint.background"),
      margin: "0 0 0 3px",
      textDecoration: "none; border-radius: 3px; padding: 0 4px",
    },
  });

  constructor() {
    this.settings = inputSettings(vscode.workspace.getConfiguration("ag2o"));
    this.table = bundledTable(this.settings.leader);
    const selector = [...this.settings.languages].map((language) => ({ language }));
    this.disposables.push(
      this.underline,
      vscode.workspace.onDidChangeTextDocument((event) => this.onChange(event)),
      vscode.window.onDidChangeTextEditorSelection((event) => this.onSelection(event)),
      vscode.window.onDidChangeActiveTextEditor(() => void this.commit()),
      vscode.workspace.onDidChangeConfiguration((event) => {
        if (event.affectsConfiguration("ag2o.input")) {
          this.settings = inputSettings(vscode.workspace.getConfiguration("ag2o"));
          this.table = merge(this.table, this.settings.leader, {});
        }
      }),
      vscode.languages.registerCompletionItemProvider(
        selector,
        this.completionProvider(),
        this.settings.leader,
      ),
      vscode.languages.registerHoverProvider(selector, {
        provideHover: (document, position) => this.hover(document, position),
      }),
      vscode.commands.registerCommand("ag2o.input.commit", () => this.commit()),
      vscode.commands.registerCommand("ag2o.input.pick", () => this.pick()),
    );
  }

  /** Adopts the server's abbreviations over the bundled ones. */
  useServerTable(
    leader: string,
    abbreviations: Record<string, string>,
    candidates: Record<string, readonly unknown[]> = {},
  ): void {
    this.table = merge(bundledTable(leader), leader, abbreviations, candidates);
  }

  get abbreviationTable(): Table {
    return this.table;
  }

  private enabled(document: vscode.TextDocument): boolean {
    return this.settings.enabled && this.settings.languages.has(document.languageId);
  }

  private end(pending: Pending): number {
    return pending.start + this.table.leader.length + pending.abbreviation.length;
  }

  private setPending(pending: Pending | undefined): void {
    this.pending = pending;
    void vscode.commands.executeCommand("setContext", "ag2o.input.active", pending !== undefined);
    this.decorate();
  }

  /** Opens the suggestion list for the pending abbreviation. */
  private suggest(): void {
    // An empty abbreviation would list everything; wait for a character.
    if (this.pending === undefined || this.pending.abbreviation === "") return;
    void vscode.commands.executeCommand("editor.action.triggerSuggest");
  }

  private decorate(): void {
    for (const editor of vscode.window.visibleTextEditors) {
      const pending = this.pending;
      if (pending === undefined || editor.document !== pending.document) {
        editor.setDecorations(this.underline, []);
        continue;
      }
      const preview = step(this.table, pending.abbreviation);
      const symbol = preview.kind === "pending" ? preview.preview : undefined;
      const range = new vscode.Range(
        pending.document.positionAt(pending.start),
        pending.document.positionAt(this.end(pending)),
      );
      editor.setDecorations(this.underline, [
        { range, renderOptions: symbol === undefined ? {} : { after: { contentText: symbol } } },
      ]);
    }
  }

  private onChange(event: vscode.TextDocumentChangeEvent): void {
    if (this.applying > 0 || !this.enabled(event.document)) return;
    const editor = vscode.window.activeTextEditor;
    if (
      editor === undefined ||
      editor.document !== event.document ||
      editor.selections.length !== 1
    ) {
      if (this.pending?.document === event.document) this.setPending(undefined);
      return;
    }
    if (event.contentChanges.length !== 1) {
      if (this.pending !== undefined) this.setPending(undefined);
      return;
    }
    const change = event.contentChanges[0];
    const pending = this.pending;
    if (pending === undefined || pending.document !== event.document) {
      if (change.text === this.table.leader && change.rangeLength === 0) {
        this.setPending({ document: event.document, start: change.rangeOffset, abbreviation: "" });
      }
      return;
    }
    this.track(pending, change);
  }

  /** Follows an edit of the document whose abbreviation is pending. */
  private track(pending: Pending, change: vscode.TextDocumentContentChangeEvent): void {
    const end = this.end(pending);
    if (change.rangeOffset + change.rangeLength <= pending.start) {
      // An edit before the abbreviation shifts it.
      pending.start += change.text.length - change.rangeLength;
      this.decorate();
      return;
    }
    if (change.rangeLength === 0 && change.rangeOffset === end && oneCodePoint(change.text)) {
      this.typed(pending, change.text);
      return;
    }
    if (
      change.text === "" &&
      change.rangeOffset + change.rangeLength === end &&
      change.rangeOffset > pending.start
    ) {
      // Backspace inside the abbreviation shortens it. Deleting closes the
      // suggestion list, so ask for the completions of what is left.
      pending.abbreviation = pending.abbreviation.slice(
        0,
        change.rangeOffset - pending.start - this.table.leader.length,
      );
      this.decorate();
      this.suggest();
      return;
    }
    this.setPending(undefined);
  }

  private typed(pending: Pending, character: string): void {
    const result = type(this.table, pending.abbreviation, character);
    if (result.kind === "extend") {
      const corrected = step(this.table, pending.abbreviation).kind === "invalid";
      pending.abbreviation = result.abbreviation;
      if (result.step.kind === "replace") void this.replace(pending, result.step.symbol);
      else {
        this.decorate();
        if (corrected) this.suggest();
      }
      return;
    }
    const kept = mistyped(this.table, pending.abbreviation, character);
    if (kept !== undefined) {
      // Keep a mistake pending so that deleting it restores the preview.
      pending.abbreviation = kept;
      this.decorate();
      return;
    }
    this.setPending(undefined);
    const replaced =
      result.symbol === undefined ? Promise.resolve() : this.replace(pending, result.symbol, false);
    if (character === this.table.leader) {
      // The leader ends one abbreviation and starts the next.
      const shift =
        result.symbol === undefined
          ? 0
          : result.symbol.length - (this.end(pending) - pending.start);
      const start = this.end(pending) + shift;
      void replaced.then(() =>
        this.setPending({ document: pending.document, start, abbreviation: "" }),
      );
    }
  }

  private async replace(pending: Pending, symbol: string, clear = true): Promise<void> {
    const document = pending.document;
    const editor = vscode.window.visibleTextEditors.find(
      (candidate) => candidate.document === document,
    );
    if (clear) this.setPending(undefined);
    if (editor === undefined) return;
    const range = new vscode.Range(
      document.positionAt(pending.start),
      document.positionAt(this.end(pending)),
    );
    this.applying++;
    try {
      await editor.edit((builder) => builder.replace(range, symbol), {
        undoStopBefore: false,
        undoStopAfter: false,
      });
    } finally {
      this.applying--;
    }
  }

  private onSelection(event: vscode.TextEditorSelectionChangeEvent): void {
    const pending = this.pending;
    if (pending === undefined || event.textEditor.document !== pending.document) return;
    const selection = event.selections[0];
    const offset = pending.document.offsetAt(selection.active);
    if (
      event.selections.length !== 1 ||
      !selection.isEmpty ||
      offset < pending.start ||
      offset > this.end(pending)
    ) {
      void this.commit();
    }
  }

  /** Replaces the pending abbreviation by its symbol, if it has one. */
  async commit(): Promise<void> {
    const pending = this.pending;
    if (pending === undefined) return;
    const symbol = this.table.symbols.get(pending.abbreviation);
    this.setPending(undefined);
    if (symbol !== undefined) await this.replace(pending, symbol, false);
  }

  private completionProvider(): vscode.CompletionItemProvider {
    return {
      provideCompletionItems: (document, position) => {
        const pending = this.pending;
        if (pending === undefined || pending.document !== document) return undefined;
        const offset = document.offsetAt(position);
        if (offset !== this.end(pending)) return undefined;
        const range = new vscode.Range(document.positionAt(pending.start), position);
        const entries = completionEntries(this.table, pending.abbreviation, completionLimit);
        const items = entries.map((entry, index) => this.completionItem(entry, index, range));
        return new vscode.CompletionList(items, entries.length >= completionLimit);
      },
    };
  }

  private completionItem(
    { key, symbol }: { key: string; symbol: string },
    index: number,
    range: vscode.Range,
  ): vscode.CompletionItem {
    // The symbol leads, as the reader looks for it; the abbreviation
    // that types it and its code point follow, muted.
    const item = new vscode.CompletionItem(
      {
        label: symbol,
        detail: `  ${this.table.leader}${key}`,
        description: codePointLabel(symbol.codePointAt(0) ?? 0),
      },
      vscode.CompletionItemKind.Operator,
    );
    item.insertText = symbol;
    item.filterText = `${this.table.leader}${key}`;
    item.sortText = String(index).padStart(4, "0");
    item.range = range;
    item.command = { command: "ag2o.input.cancel", title: "" };
    return item;
  }

  /** Called after a completion replaced the abbreviation. */
  cancel(): void {
    this.setPending(undefined);
  }

  private hover(
    document: vscode.TextDocument,
    position: vscode.Position,
  ): vscode.Hover | undefined {
    const line = document.lineAt(position.line).text;
    const codePoint = line.codePointAt(position.character);
    if (codePoint === undefined || codePoint < 0x80) return undefined;
    const symbol = String.fromCodePoint(codePoint);
    const ways = howToType(this.table, symbol);
    if (ways.length === 0) return undefined;
    const typed = ways.slice(0, 4).map(code).join(", ");
    const markdown = new vscode.MarkdownString();
    markdown.appendMarkdown(`Type ${code(symbol)} with ${typed} (${codePointLabel(codePoint)})`);
    const range = new vscode.Range(position, position.translate(0, symbol.length));
    return new vscode.Hover(markdown, range);
  }

  private async pick(): Promise<void> {
    const items = [...this.table.sources.entries()].map(([symbol, keys]) => ({
      label: symbol,
      description: keys.map((key) => this.table.leader + key).join("  "),
    }));
    const choice = await vscode.window.showQuickPick(items, {
      title: "Insert a Unicode symbol",
      placeHolder: "Type an abbreviation, such as to, bN or Gl",
      matchOnDescription: true,
    });
    const editor = vscode.window.activeTextEditor;
    if (choice === undefined || editor === undefined) return;
    await editor.edit((builder) => {
      for (const selection of editor.selections) builder.replace(selection, choice.label);
    });
  }

  dispose(): void {
    for (const disposable of this.disposables) disposable.dispose();
  }
}

/** Markdown inline code; the doubled backticks allow a backtick inside. */
function code(text: string): string {
  return `\`\` ${text} \`\``;
}

function codePointLabel(codePoint: number): string {
  return `U+${codePoint.toString(16).toUpperCase().padStart(4, "0")}`;
}
