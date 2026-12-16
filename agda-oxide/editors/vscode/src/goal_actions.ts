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
    const goal =
      request.goal === undefined
        ? goals.find((candidate) => {
            const range = candidate.range;
            const active = editor.selection.active;
            return new vscode.Range(
              range.start.line,
              range.start.character,
              range.end.line,
              range.end.character,
            ).contains(active);
          })
        : goals.find((candidate) => candidate.id === request.goal);
    if (goal === undefined) {
      void vscode.window.showWarningMessage(
        `${command.title}: place the cursor in a goal (? or {! !}).`,
      );
      return;
    }
    let expression = request.expression ?? (goal.contents === "" ? undefined : goal.contents);
    if (expression === undefined && command.expression === "required") {
      expression = await vscode.window.showInputBox({
        title: `${command.title} in ?${goal.id}`,
        prompt: command.prompt,
        placeHolder: goal.type.text,
        ignoreFocusOut: true,
      });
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
      if (command.kind === "edit") {
        const result = await this.session.execute<EditResult | null>(protocol, args);
        if (result !== null && result.applied === false) {
          void vscode.window.showWarningMessage(
            `${command.title}: the editor did not apply the server's edit.`,
          );
        }
      } else {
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

  /** Registers one VS Code command per entry of the command table. */
  register(activeEditor: () => vscode.TextEditor | undefined): vscode.Disposable[] {
    return goalCommands.map((command) =>
      vscode.commands.registerCommand(command.id, (request?: Partial<GoalRequest>) => {
        const editor = request?.editor ?? activeEditor();
        if (editor === undefined) return;
        return this.run(command, { ...request, editor });
      }),
    );
  }
}

export function commandById(id: string): GoalCommand {
  const command = goalCommands.find((candidate) => candidate.id === id);
  if (command === undefined) throw new Error(`unknown goal command ${id}`);
  return command;
}
