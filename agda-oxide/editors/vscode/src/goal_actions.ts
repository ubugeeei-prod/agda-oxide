// Running the Agda-mode commands: find the goal at the cursor, collect its
// expression, send the protocol command for the document version the
// editor shows, and report the result. Edits arrive through the server's
// `workspace/applyEdit`, which the language client applies.

import * as vscode from "vscode";
import type { Session } from "./client";
import { goalCommands, protocolFor, type GoalCommand } from "./commands";
import type { GoalStore } from "./goals";
import type { CommandArguments, Display, EditResult, Goal, QueryResult, Range } from "./protocol";

export type ResultSink = (
  editor: vscode.TextEditor,
  range: Range | undefined,
  title: string,
  display: Display,
  error?: boolean,
) => void;

export type GoalRequest = {
  editor: vscode.TextEditor;
  /** A goal id of the document's current version; the cursor's goal otherwise. */
  goal?: string;
  expression?: string;
};

/** What a command receives from a code lens, a quick fix, a hover link or
    the goal tree: a goal of a document, which need not be active. */
type Invocation = {
  editor?: vscode.TextEditor;
  uri?: string | vscode.Uri;
  goal?: string | { id: string };
  expression?: string;
  kind?: string;
};

export class GoalActions {
  constructor(
    private readonly session: Session,
    private readonly goals: GoalStore,
    private readonly show: ResultSink,
  ) {}

  /** The goals of `document`'s current version, asking the server if needed. */
  async currentGoals(document: vscode.TextDocument): Promise<Goal[]> {
    let entry = this.goals.get(document.uri);
    if (
      this.session.supported.infoview &&
      (entry?.source !== "server" || entry.version !== document.version)
    ) {
      await this.goals.refresh(document.uri);
      entry = this.goals.get(document.uri);
    }
    return entry?.goals ?? [];
  }

  async run(command: GoalCommand, request: GoalRequest): Promise<void> {
    const { editor } = request;
    const document = editor.document;
    if (document.languageId !== "agda") return;
    if (this.session.state !== "running") {
      void vscode.window.showWarningMessage("The Agda language server is not running.");
      return;
    }
    const protocol = protocolFor(command, this.session.supported.commands);
    if (protocol === undefined) {
      void vscode.window.showInformationMessage(
        `This ag2o server does not implement “${command.title}” yet.`,
      );
      return;
    }
    const goals = await this.currentGoals(document);
    const goal = goals.find((candidate) =>
      request.goal === undefined
        ? rangeOf(candidate).contains(editor.selection.active)
        : candidate.id === request.goal,
    );
    if (goal === undefined) {
      void vscode.window.showWarningMessage(
        `${command.title}: place the cursor in a goal (? or {! !}).`,
      );
      return;
    }
    let expression = request.expression ?? (goal.contents === "" ? undefined : goal.contents);
    if (expression === undefined && command.expression === "required") {
      expression = await askExpression(command, goal);
      if (expression === undefined) return;
      // An empty answer sends no expression: case split then binds the
      // goal type's arguments, as Agda does.
      if (expression.trim() === "") expression = undefined;
    }
    const args: CommandArguments = {
      uri: document.uri.toString(),
      version: document.version,
      goal: goal.id,
    };
    if (expression !== undefined && command.expression !== "none") args.expression = expression;
    if (command.mode !== undefined) args.mode = command.mode;
    try {
      if (command.kind === "edit") await this.edit(command, protocol, document, args);
      else {
        const result = await this.session.execute<QueryResult | null>(protocol, args);
        if (result?.result !== undefined)
          this.show(editor, goal.range, `${command.title} · ?${goal.id}`, result.result);
      }
    } catch (error) {
      const message = error instanceof Error ? error.message : String(error);
      this.show(editor, goal.range, `${command.title} failed`, { text: message }, true);
      void vscode.window.showErrorMessage(`${command.title}: ${message}`);
    }
  }

  /** Runs a command whose result the server applies to `document`. */
  private async edit(
    command: GoalCommand,
    protocol: string,
    document: vscode.TextDocument,
    args: CommandArguments,
  ): Promise<void> {
    const flash = this.flashEdits(document);
    const result = await this.session
      .execute<EditResult | null>(protocol, args)
      .finally(() => setTimeout(() => flash.dispose(), 1500));
    if (result !== null && result.applied === false) {
      void vscode.window.showWarningMessage(
        `${command.title}: the editor did not apply the server's edit.`,
      );
    }
  }

  /** Briefly highlights what the server's edit to `document` inserts, so
      the result of a give or a split is seen where it lands. */
  private flashEdits(document: vscode.TextDocument): vscode.Disposable {
    const ranges: vscode.Range[] = [];
    const listener = vscode.workspace.onDidChangeTextDocument((event) => {
      if (event.document !== document) return;
      for (const change of event.contentChanges) {
        const start = change.range.start;
        const end = document.positionAt(document.offsetAt(start) + change.text.length);
        if (!start.isEqual(end)) ranges.push(new vscode.Range(start, end));
      }
      const editor = vscode.window.visibleTextEditors.find((shown) => shown.document === document);
      if (editor === undefined || ranges.length === 0) return;
      editor.setDecorations(this.inserted, ranges);
      clearTimeout(this.flashTimer);
      this.flashTimer = setTimeout(() => editor.setDecorations(this.inserted, []), 900);
    });
    return listener;
  }

  private readonly inserted = vscode.window.createTextEditorDecorationType({
    backgroundColor: new vscode.ThemeColor("diffEditor.insertedTextBackground"),
    borderRadius: "2px",
  });
  private flashTimer: ReturnType<typeof setTimeout> | undefined;

  /** Registers one VS Code command per entry of the command table. */
  register(activeEditor: () => vscode.TextEditor | undefined): vscode.Disposable[] {
    return [
      this.inserted,
      ...goalCommands.map((command) =>
        vscode.commands.registerCommand(command.id, async (invocation?: Invocation) => {
          const editor = await editorFor(invocation, activeEditor);
          if (editor === undefined) return;
          const goal = typeof invocation?.goal === "object" ? invocation.goal.id : invocation?.goal;
          return this.run(command, { editor, goal, expression: invocation?.expression });
        }),
      ),
    ];
  }
}

function rangeOf({ range: { start, end } }: Goal): vscode.Range {
  return new vscode.Range(start.line, start.character, end.line, end.character);
}

/** Asks for the expression a command needs; `undefined` when dismissed. */
function askExpression(command: GoalCommand, goal: Goal): Thenable<string | undefined> {
  return vscode.window.showInputBox({
    title: `${command.title} in ?${goal.id}`,
    prompt: command.prompt,
    placeHolder: goal.type.text,
    ignoreFocusOut: true,
  });
}

export function commandById(id: string): GoalCommand {
  const command = goalCommands.find((candidate) => candidate.id === id);
  if (command === undefined) throw new Error(`unknown goal command ${id}`);
  return command;
}

/** The editor an invocation means: its own, the one showing its document
    (opened if needed), or the active Agda editor. */
async function editorFor(
  invocation: Invocation | undefined,
  activeEditor: () => vscode.TextEditor | undefined,
): Promise<vscode.TextEditor | undefined> {
  if (invocation?.editor !== undefined) return invocation.editor;
  const raw: unknown = invocation?.uri;
  const uri =
    typeof raw === "string" ? vscode.Uri.parse(raw) : raw instanceof vscode.Uri ? raw : undefined;
  if (uri === undefined) return activeEditor();
  const shown = vscode.window.visibleTextEditors.find(
    (editor) => editor.document.uri.toString() === uri.toString(),
  );
  return shown ?? vscode.window.showTextDocument(uri, { preserveFocus: false });
}
