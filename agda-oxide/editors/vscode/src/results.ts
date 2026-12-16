// Results of the query commands run from the editor (goal type, infer,
// normalise): shown after the goal as ghost text until the next edit, with
// the whole text on hover, and kept in the output channel. The infoview's
// own command bar shows the results of commands run there.

import * as vscode from "vscode";
import type { Display, Range } from "./protocol";
import { toRange } from "./goals";
import { inlineSummary } from "./status_text";

export class Results implements vscode.Disposable {
  private readonly decoration = vscode.window.createTextEditorDecorationType({
    after: {
      color: new vscode.ThemeColor("editorCodeLens.foreground"),
      margin: "0 0 0 1em",
      fontStyle: "italic",
    },
    isWholeLine: false,
  });
  private readonly disposables: vscode.Disposable[] = [this.decoration];
  private shown: vscode.TextEditor | undefined;

  constructor(private readonly output: vscode.LogOutputChannel) {
    this.disposables.push(
      vscode.workspace.onDidChangeTextDocument((event) => {
        if (this.shown?.document === event.document && event.contentChanges.length > 0)
          this.clear();
      }),
    );
  }

  show(
    editor: vscode.TextEditor,
    range: Range | undefined,
    title: string,
    display: Display,
    error = false,
  ): void {
    this.output[error ? "warn" : "info"](`${title}\n${display.text}`);
    if (range === undefined) {
      void vscode.window[error ? "showErrorMessage" : "showInformationMessage"](
        `${title}: ${inlineSummary(display.text)}`,
      );
      return;
    }
    this.clear();
    const at = toRange(range).end;
    const hover = new vscode.MarkdownString()
      .appendMarkdown(`**${title}**\n\n`)
      .appendCodeblock(display.text, "agda");
    editor.setDecorations(this.decoration, [
      {
        range: new vscode.Range(at, at),
        hoverMessage: hover,
        renderOptions: {
          after: { contentText: `${error ? "✗" : "⟶"} ${inlineSummary(display.text)}` },
        },
      },
    ]);
    this.shown = editor;
  }

  clear(): void {
    this.shown?.setDecorations(this.decoration, []);
    this.shown = undefined;
  }

  dispose(): void {
    for (const disposable of this.disposables) disposable.dispose();
  }
}
