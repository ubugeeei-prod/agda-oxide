// Goals made actionable where the reader looks: a code lens row of Agda's
// commands above each line with a goal, the same commands and the proof
// search's checked fills as quick fixes (Ctrl+. / Cmd+.) and on the
// context menu, "Show in infoview" on a diagnostic, and context keys that
// say whether the cursor is in a goal, for menus and keys.

import * as vscode from "vscode";
import type { Session } from "./client";
import type { GoalStore } from "./goals";
import type { Goal } from "./protocol";
import { lensActions, quickActions, type FillsResult } from "./goal_menu";

export class GoalLens implements vscode.Disposable {
  private readonly disposables: vscode.Disposable[] = [];
  private readonly lensChanged = new vscode.EventEmitter<void>();
  /** Checked fills per document version and goal, most recent last. */
  private readonly fills = new Map<string, Promise<FillsResult | undefined>>();

  constructor(
    private readonly session: Session,
    private readonly goals: GoalStore,
  ) {
    const selector = [
      { scheme: "file", language: "agda" },
      { scheme: "untitled", language: "agda" },
    ];
    this.disposables.push(
      this.lensChanged,
      vscode.languages.registerCodeLensProvider(selector, {
        onDidChangeCodeLenses: this.lensChanged.event,
        provideCodeLenses: (document) => this.lenses(document),
      }),
      vscode.languages.registerCodeActionsProvider(
        selector,
        {
          provideCodeActions: (document, range, context) => this.actions(document, range, context),
        },
        { providedCodeActionKinds: [vscode.CodeActionKind.QuickFix] },
      ),
      goals.onDidChange(() => {
        this.lensChanged.fire();
        this.updateContext(vscode.window.activeTextEditor);
      }),
      vscode.window.onDidChangeTextEditorSelection((event) => this.updateContext(event.textEditor)),
      vscode.window.onDidChangeActiveTextEditor((editor) => this.updateContext(editor)),
      vscode.workspace.onDidChangeConfiguration((event) => {
        if (event.affectsConfiguration("ag2o.goals.codeLens")) this.lensChanged.fire();
      }),
    );
    this.updateContext(vscode.window.activeTextEditor);
  }

  private lenses(document: vscode.TextDocument): vscode.CodeLens[] {
    if (vscode.workspace.getConfiguration("ag2o").get<boolean>("goals.codeLens") === false)
      return [];
    const entry = this.goals.get(document.uri);
    if (entry === undefined || entry.version !== document.version) return [];
    const supported = this.session.supported.commands;
    const lenses: vscode.CodeLens[] = [];
    const lines = new Set<number>();
    for (const goal of entry.goals) {
      const line = goal.range.start.line;
      // Several goals on a line share the row: each names its goal.
      const first = !lines.has(line);
      lines.add(line);
      const range = new vscode.Range(line, 0, line, 0);
      for (const action of lensActions(goal, supported, first))
        lenses.push(
          new vscode.CodeLens(range, {
            title: action.title,
            tooltip: action.tooltip,
            command: action.command,
            arguments: [{ goal: goal.id, uri: document.uri.toString() }],
          }),
        );
    }
    return lenses;
  }

  private async actions(
    document: vscode.TextDocument,
    range: vscode.Range | vscode.Selection,
    context: vscode.CodeActionContext,
  ): Promise<vscode.CodeAction[]> {
    const actions: vscode.CodeAction[] = [];
    const goal = this.goals.goalAt(document, range.start);
    if (goal !== undefined) {
      const fills = await this.searched(document, goal);
      for (const action of quickActions(goal, this.session.supported.commands, fills)) {
        const code = new vscode.CodeAction(action.title, vscode.CodeActionKind.QuickFix);
        code.isPreferred = action.preferred;
        code.command = {
          title: action.title,
          command: action.command,
          arguments: [
            { goal: goal.id, uri: document.uri.toString(), expression: action.expression },
          ],
        };
        actions.push(code);
      }
    }
    for (const diagnostic of context.diagnostics) {
      if (diagnostic.severity !== vscode.DiagnosticSeverity.Error) continue;
      const show = new vscode.CodeAction("Show in infoview", vscode.CodeActionKind.QuickFix);
      show.diagnostics = [diagnostic];
      show.command = {
        title: "Show in infoview",
        command: "ag2o.infoview.reveal",
        arguments: [document.uri.toString(), diagnostic.range.start],
      };
      actions.push(show);
    }
    return actions;
  }

  /** The proof search's fills for `goal`, when the server searches and
      has answered quickly enough; asked once per version and goal. */
  private async searched(
    document: vscode.TextDocument,
    goal: Goal,
  ): Promise<FillsResult | undefined> {
    if (!this.session.supported.flags.has("synthesis")) return undefined;
    const key = `${document.uri.toString()}|${document.version}|${goal.id}`;
    let search = this.fills.get(key);
    if (search === undefined) {
      if (this.fills.size >= 32) this.fills.delete(this.fills.keys().next().value!);
      const tokens = new vscode.CancellationTokenSource();
      const timer = setTimeout(() => tokens.cancel(), 20_000);
      search = this.session
        .request<FillsResult>(
          "synthesis",
          "ag2o/fills",
          {
            textDocument: { uri: document.uri.toString() },
            position: goal.range.start,
          },
          tokens.token,
        )
        .catch(() => undefined)
        .finally(() => clearTimeout(timer));
      this.fills.set(key, search);
    }
    // A quick fix list cannot wait for a long search; it shows the fills
    // the next time once they are known.
    return Promise.race([search, new Promise<undefined>((done) => setTimeout(done, 400))]);
  }

  private updateContext(editor: vscode.TextEditor | undefined): void {
    const goal =
      editor?.document.languageId === "agda"
        ? this.goals.goalAt(editor.document, editor.selection.active)
        : undefined;
    const empty = goal !== undefined && (goal.contents ?? "").trim() === "";
    void vscode.commands.executeCommand("setContext", "ag2o.cursorInGoal", goal !== undefined);
    void vscode.commands.executeCommand("setContext", "ag2o.cursorInEmptyGoal", empty);
  }

  dispose(): void {
    for (const disposable of this.disposables) disposable.dispose();
  }
}
