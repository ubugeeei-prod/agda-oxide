// The status bar item: whether the server runs, whether the active document
// is being checked, and its errors and goals. Clicking it opens the
// infoview.

import * as vscode from "vscode";
import type { Session } from "./client";
import type { GoalStore } from "./goals";
import { statusText } from "./status_text";

export class Status implements vscode.Disposable {
  private readonly item = vscode.window.createStatusBarItem(
    "ag2o.status",
    vscode.StatusBarAlignment.Left,
    100,
  );
  private readonly checking = new Set<string>();
  private readonly disposables: vscode.Disposable[] = [];

  constructor(
    private readonly session: Session,
    private readonly goals: GoalStore,
  ) {
    this.item.name = "Agda Oxide";
    this.item.command = "ag2o.infoview.toggle";
    this.disposables.push(
      this.item,
      session.onDidChangeState(() => this.update()),
      session.onDidCheck((check) => {
        this.checking.delete(check.uri);
        this.update();
      }),
      vscode.workspace.onDidChangeTextDocument((event) => {
        if (event.document.languageId !== "agda" || event.contentChanges.length === 0) return;
        this.checking.add(event.document.uri.toString());
        this.update();
      }),
      vscode.languages.onDidChangeDiagnostics((event) => {
        for (const uri of event.uris) this.checking.delete(uri.toString());
        this.update();
      }),
      goals.onDidChange(() => this.update()),
      vscode.window.onDidChangeActiveTextEditor(() => this.update()),
    );
    this.update();
  }

  private update(): void {
    const editor = vscode.window.activeTextEditor;
    if (editor === undefined || editor.document.languageId !== "agda") {
      this.item.hide();
      return;
    }
    const uri = editor.document.uri;
    let errors = 0;
    let warnings = 0;
    for (const diagnostic of vscode.languages.getDiagnostics(uri)) {
      if (diagnostic.severity === vscode.DiagnosticSeverity.Error) errors++;
      else if (diagnostic.severity === vscode.DiagnosticSeverity.Warning) warnings++;
    }
    const { text, tooltip, severity } = statusText({
      server: this.session.state,
      checking: this.checking.has(uri.toString()),
      errors,
      warnings,
      goals: this.goals.get(uri)?.goals.length ?? 0,
    });
    this.item.text = text;
    this.item.tooltip = `${tooltip}\nClick to toggle the infoview`;
    this.item.accessibilityInformation = { label: `Agda: ${tooltip}` };
    this.item.backgroundColor =
      severity === "error" ? new vscode.ThemeColor("statusBarItem.errorBackground") : undefined;
    this.item.show();
  }

  dispose(): void {
    for (const disposable of this.disposables) disposable.dispose();
  }
}
