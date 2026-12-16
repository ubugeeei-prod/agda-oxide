// The status bar item: whether the server runs, whether the active document
// is being checked, and its errors and goals, with a tooltip that links the
// next steps. Clicking it toggles the infoview. A language status item (the
// `{}` beside the language mode) shows the server itself.

import * as vscode from "vscode";
import type { Session } from "./client";
import type { GoalStore } from "./goals";
import * as path from "node:path";
import { statusText } from "./status_text";

export class Status implements vscode.Disposable {
  private readonly item = vscode.window.createStatusBarItem(
    "ag2o.status",
    vscode.StatusBarAlignment.Left,
    100,
  );
  private readonly server = vscode.languages.createLanguageStatusItem("ag2o.server", {
    language: "agda",
  });
  private readonly checking = new Set<string>();
  private readonly disposables: vscode.Disposable[] = [];

  constructor(
    private readonly session: Session,
    private readonly goals: GoalStore,
  ) {
    this.item.name = "Agda Oxide";
    this.item.command = "ag2o.infoview.toggle";
    this.server.name = "Agda language server";
    this.disposables.push(
      this.item,
      this.server,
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

  private updateServer(checking: boolean): void {
    const state = this.session.state;
    const version = this.session.supported.version;
    this.server.text =
      state === "running" ? "ag2o" : state === "starting" ? "ag2o starting" : "ag2o stopped";
    this.server.detail =
      state === "running" ? (version > 0 ? `protocol ${version}` : "plain LSP") : undefined;
    this.server.busy = state === "starting" || checking;
    this.server.severity =
      state === "stopped"
        ? vscode.LanguageStatusSeverity.Warning
        : vscode.LanguageStatusSeverity.Information;
    this.server.command =
      state === "stopped"
        ? { command: "ag2o.restartServer", title: "Start" }
        : { command: "ag2o.showOutput", title: "Output" };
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
    const checking = this.checking.has(uri.toString());
    const goals = this.goals.get(uri)?.goals.length ?? 0;
    const { text, tooltip } = statusText({
      server: this.session.state,
      checking,
      errors,
      warnings,
      goals,
    });
    this.updateServer(checking);
    this.item.text = text;
    this.item.tooltip = richTooltip(path.basename(uri.path), tooltip, {
      errors,
      warnings,
      goals,
      running: this.session.state === "running",
    });
    this.item.accessibilityInformation = { label: `Agda: ${tooltip}` };
    this.item.show();
  }

  dispose(): void {
    for (const disposable of this.disposables) disposable.dispose();
  }
}

/** The item's tooltip: the document's state, and links to what to do next. */
function richTooltip(
  file: string,
  summary: string,
  counts: { errors: number; warnings: number; goals: number; running: boolean },
): vscode.MarkdownString {
  const markdown = new vscode.MarkdownString(undefined, true);
  markdown.isTrusted = {
    enabledCommands: [
      "ag2o.infoview.toggle",
      "ag2o.goal.next",
      "ag2o.showCommands",
      "ag2o.restartServer",
      "ag2o.showOutput",
      "workbench.actions.view.problems",
    ],
  };
  markdown.appendMarkdown(`**Agda** · ${file}\n\n`);
  markdown.appendMarkdown(
    `$(error) ${counts.errors} · $(warning) ${counts.warnings} · $(target) ${counts.goals} — ${summary}\n\n`,
  );
  markdown.appendMarkdown("---\n\n");
  const links = [
    "[$(open-preview) Infoview](command:ag2o.infoview.toggle)",
    counts.goals > 0 ? "[$(arrow-right) Next goal](command:ag2o.goal.next)" : "",
    counts.errors > 0 ? "[$(error) Problems](command:workbench.actions.view.problems)" : "",
    "[$(keyboard) Commands and keys](command:ag2o.showCommands)",
    counts.running
      ? "[$(output) Output](command:ag2o.showOutput)"
      : "[$(debug-restart) Start server](command:ag2o.restartServer)",
  ].filter(Boolean);
  markdown.appendMarkdown(links.join(" &nbsp; "));
  return markdown;
}
