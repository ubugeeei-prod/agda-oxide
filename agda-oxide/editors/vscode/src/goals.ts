// The goals of each open Agda document: the server's `ag2o/goals` when it
// serves them, else the lexical scan. The store decorates goals in the
// editor, moves between them, and feeds the sidebar's goal tree.

import * as vscode from "vscode";
import type { Session } from "./client";
import { scannedGoals } from "./holes";
import type { WorkspaceGoals } from "./workspace_goals";
import { goalAt, neighbourGoal, type Goal, type Range } from "./protocol";

export type DocumentGoals = {
  uri: vscode.Uri;
  /** The document version the goals describe. */
  version: number;
  goals: Goal[];
  /** `server` goals carry types and contexts; `scan` goals only ranges. */
  source: "server" | "scan";
};

export function toRange(range: Range): vscode.Range {
  return new vscode.Range(
    range.start.line,
    range.start.character,
    range.end.line,
    range.end.character,
  );
}

export class GoalStore implements vscode.Disposable, vscode.TreeDataProvider<GoalNode> {
  private readonly byUri = new Map<string, DocumentGoals>();
  private readonly changed = new vscode.EventEmitter<vscode.Uri>();
  private readonly treeChanged = new vscode.EventEmitter<GoalNode | undefined>();
  private readonly disposables: vscode.Disposable[] = [];
  private readonly timers = new Map<string, ReturnType<typeof setTimeout>>();
  private readonly goalDecoration = vscode.window.createTextEditorDecorationType({
    backgroundColor: new vscode.ThemeColor("editor.wordHighlightBackground"),
    borderRadius: "3px",
    overviewRulerColor: new vscode.ThemeColor("editorOverviewRuler.warningForeground"),
    overviewRulerLane: vscode.OverviewRulerLane.Center,
    after: {
      color: new vscode.ThemeColor("editorCodeLens.foreground"),
      margin: "0 0 0 3px",
      fontStyle: "italic",
    },
  });

  /** Fires when a document's goals change. */
  readonly onDidChange = this.changed.event;
  readonly onDidChangeTreeData = this.treeChanged.event;

  constructor(
    private readonly session: Session,
    private readonly workspaceGoals: WorkspaceGoals,
  ) {
    this.disposables.push(
      workspaceGoals.onDidChange(() => this.treeChanged.fire(undefined)),
      this.goalDecoration,
      vscode.window.registerTreeDataProvider("ag2o.goals", this),
      vscode.workspace.onDidChangeTextDocument((event) => this.schedule(event.document)),
      vscode.workspace.onDidOpenTextDocument((document) => this.schedule(document)),
      vscode.workspace.onDidCloseTextDocument((document) => this.forget(document.uri)),
      vscode.window.onDidChangeVisibleTextEditors(() => this.decorateAll()),
      session.onDidCheck((check) => void this.refresh(vscode.Uri.parse(check.uri))),
      // Documents checked before the client knew the server's features.
      session.onDidChangeState((state) => {
        if (state !== "running") return;
        for (const document of vscode.workspace.textDocuments) {
          if (document.languageId === "agda") void this.refresh(document.uri);
        }
      }),
      vscode.workspace.onDidChangeConfiguration((event) => {
        if (event.affectsConfiguration("ag2o.goals")) this.decorateAll();
      }),
    );
    for (const document of vscode.workspace.textDocuments) this.schedule(document);
  }

  get(uri: vscode.Uri): DocumentGoals | undefined {
    return this.byUri.get(uri.toString());
  }

  goalAt(document: vscode.TextDocument, position: vscode.Position): Goal | undefined {
    const entry = this.get(document.uri);
    return entry === undefined ? undefined : goalAt(entry.goals, position);
  }

  private schedule(document: vscode.TextDocument): void {
    if (document.languageId !== "agda") return;
    const key = document.uri.toString();
    clearTimeout(this.timers.get(key));
    // The scan is cheap; it keeps decorations in place while the server checks.
    this.timers.set(
      key,
      setTimeout(() => {
        this.timers.delete(key);
        const existing = this.byUri.get(key);
        if (existing?.source === "server" && existing.version === document.version) return;
        this.set(
          {
            uri: document.uri,
            version: document.version,
            goals: scannedGoals(document.getText()),
            source: "scan",
          },
          existing,
        );
      }, 60),
    );
  }

  /** Asks the server for the document's goals, keeping the scan on failure. */
  async refresh(uri: vscode.Uri): Promise<void> {
    if (!this.session.supported.infoview) return;
    const document = vscode.workspace.textDocuments.find(
      (candidate) => candidate.uri.toString() === uri.toString(),
    );
    if (document === undefined) return;
    try {
      const result = await this.session.goals(uri);
      if (result === undefined || result.version !== document.version) return;
      this.set(
        { uri, version: result.version, goals: result.goals, source: "server" },
        this.get(uri),
      );
    } catch (error) {
      this.session.output.warn(`ag2o/goals failed for ${uri.toString()}: ${String(error)}`);
    }
  }

  private set(entry: DocumentGoals, previous: DocumentGoals | undefined): void {
    this.byUri.set(entry.uri.toString(), entry);
    this.decorate(entry.uri);
    if (previous === undefined || !sameGoals(previous, entry)) {
      this.changed.fire(entry.uri);
      this.treeChanged.fire(undefined);
    }
  }

  private forget(uri: vscode.Uri): void {
    if (this.byUri.delete(uri.toString())) {
      this.changed.fire(uri);
      this.treeChanged.fire(undefined);
    }
  }

  private decorateAll(): void {
    for (const editor of vscode.window.visibleTextEditors) this.decorate(editor.document.uri);
  }

  private decorate(uri: vscode.Uri): void {
    const enabled =
      vscode.workspace.getConfiguration("ag2o").get<boolean>("goals.decorations") !== false;
    const entry = this.get(uri);
    for (const editor of vscode.window.visibleTextEditors) {
      if (editor.document.uri.toString() !== uri.toString()) continue;
      const options =
        !enabled || entry === undefined
          ? []
          : entry.goals.map((goal) => decoration(goal, entry.source));
      editor.setDecorations(this.goalDecoration, options);
    }
  }

  /** Moves the cursor to the next or previous goal of the active editor. */
  move(direction: 1 | -1): void {
    const editor = vscode.window.activeTextEditor;
    if (editor === undefined) return;
    const entry = this.get(editor.document.uri);
    const goals = entry?.goals ?? scannedGoals(editor.document.getText());
    const goal = neighbourGoal(goals, editor.selection.active, direction);
    if (goal === undefined) {
      void vscode.window.setStatusBarMessage("No goals", 2000);
      return;
    }
    reveal(editor, goal);
  }

  getTreeItem(node: GoalNode): vscode.TreeItem {
    if (node.kind === "file") {
      const item = new vscode.TreeItem(node.uri, vscode.TreeItemCollapsibleState.Expanded);
      item.description = `${node.goals.length} goal${node.goals.length === 1 ? "" : "s"}`;
      item.contextValue = "ag2o.file";
      return item;
    }
    const item = new vscode.TreeItem(`?${node.goal.id}`, vscode.TreeItemCollapsibleState.None);
    // Goals found by the scan have no type; show what the goal holds.
    const typed = node.goal.type.text !== "?";
    item.description = typed ? node.goal.type.text : (node.goal.contents ?? "");
    item.tooltip = new vscode.MarkdownString().appendCodeblock(node.goal.type.text, "agda");
    item.iconPath = new vscode.ThemeIcon("circle-large-outline");
    item.accessibilityInformation = { label: `Goal ${node.goal.id}: ${node.goal.type.text}` };
    item.command = {
      command: "vscode.open",
      title: "Show goal",
      arguments: [node.uri, { selection: toRange(node.goal.range) }],
    };
    return item;
  }

  getChildren(node?: GoalNode): GoalNode[] {
    if (node === undefined) {
      const files = [
        ...this.byUri.values(),
        ...this.workspaceGoals.entries((uri) => this.get(uri) !== undefined),
      ];
      return files
        .filter((entry) => entry.goals.length > 0)
        .sort((a, b) => a.uri.fsPath.localeCompare(b.uri.fsPath))
        .map((entry) => ({ kind: "file", uri: entry.uri, goals: entry.goals }));
    }
    if (node.kind === "file")
      return node.goals.map((goal) => ({ kind: "goal", uri: node.uri, goal }));
    return [];
  }

  /** The total number of goals in open documents. */
  get total(): number {
    let total = 0;
    for (const entry of this.byUri.values()) total += entry.goals.length;
    return total;
  }

  dispose(): void {
    for (const timer of this.timers.values()) clearTimeout(timer);
    for (const disposable of this.disposables) disposable.dispose();
    this.changed.dispose();
    this.treeChanged.dispose();
  }
}

export type GoalNode =
  | { kind: "file"; uri: vscode.Uri; goals: Goal[] }
  | { kind: "goal"; uri: vscode.Uri; goal: Goal };

function decoration(goal: Goal, source: DocumentGoals["source"]): vscode.DecorationOptions {
  const typed = source === "server" && goal.type.text !== "?";
  const hover = new vscode.MarkdownString();
  hover.appendMarkdown(`**Goal ?${goal.id}**`);
  if (typed) hover.appendCodeblock(goal.type.text, "agda");
  return {
    range: toRange(goal.range),
    hoverMessage: hover,
    renderOptions: { after: { contentText: `?${goal.id}` } },
  };
}

export function reveal(editor: vscode.TextEditor, goal: Goal): void {
  const range = toRange(goal.range);
  // Inside `{! … !}` the cursor goes after the opening brace, like Agda's.
  const start =
    goal.contents !== undefined || range.end.character - range.start.character > 1
      ? range.start.translate(0, 2)
      : range.start;
  editor.selection = new vscode.Selection(start, start);
  editor.revealRange(range, vscode.TextEditorRevealType.InCenterIfOutsideViewport);
}

function sameGoals(a: DocumentGoals, b: DocumentGoals): boolean {
  if (a.source !== b.source || a.goals.length !== b.goals.length) return false;
  return a.goals.every((goal, index) => {
    const other = b.goals[index];
    return (
      goal.id === other.id &&
      goal.type.text === other.type.text &&
      goal.range.start.line === other.range.start.line &&
      goal.range.start.character === other.range.start.character
    );
  });
}
