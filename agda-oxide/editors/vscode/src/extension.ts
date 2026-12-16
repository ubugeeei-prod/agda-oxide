// The extension's entry point: start the server, then connect the goal
// store, the infoview, the input method, the status bar and the commands.

import * as vscode from "vscode";
import { Session } from "./client";
import { GoalActions } from "./goal_actions";
import { showCheatSheet } from "./cheat_sheet";
import { GoalLens } from "./goal_lens";
import { GoalStore, reveal } from "./goals";
import { Infoview } from "./infoview_panel";
import { InputMethod } from "./input_method";
import { Results } from "./results";
import { Status } from "./status";
import { WorkspaceGoals } from "./workspace_goals";

/** What `activate` returns, for the integration tests. */
export type Api = {
  session: Session;
  goals: GoalStore;
  input: InputMethod;
  infoview: Infoview;
};

let lastAgdaEditor: vscode.TextEditor | undefined;

/** The file **Agda: New Agda file** opens: two goals to try the commands on. */
const sample = `module Example where

data ℕ : Set where
  zero : ℕ
  suc  : ℕ → ℕ

_+_ : ℕ → ℕ → ℕ
m + n = {! m !}

double : ℕ → ℕ
double n = ?
`;

export async function activate(context: vscode.ExtensionContext): Promise<Api> {
  const session = new Session();
  const workspaceGoals = new WorkspaceGoals();
  const goals = new GoalStore(session, workspaceGoals);
  const input = new InputMethod();
  const results = new Results(session.output);
  const actions = new GoalActions(session, goals, (editor, range, title, display, error) =>
    results.show(editor, range, title, display, error),
  );
  const infoview = new Infoview(context, session);
  const status = new Status(session, goals);
  const lens = new GoalLens(session, goals);
  const activeEditor = () => {
    const editor = vscode.window.activeTextEditor;
    return editor?.document.languageId === "agda" ? editor : lastAgdaEditor;
  };
  const shown = infoview;

  context.subscriptions.push(
    session,
    workspaceGoals,
    goals,
    input,
    shown,
    results,
    status,
    lens,
    vscode.window.onDidChangeActiveTextEditor((editor) => {
      if (editor?.document.languageId === "agda") lastAgdaEditor = editor;
    }),
    vscode.workspace.onDidOpenTextDocument((document) => {
      if (document.languageId === "agda") autoOpen(shown);
    }),
    vscode.workspace.registerTextDocumentContentProvider("agx-builtin", {
      provideTextDocumentContent: async (uri) => (await session.virtualDocument(uri)) ?? "",
    }),
    session.onDidChangeState((state) => {
      if (state === "running") void loadServerAbbreviations(session, input);
    }),
    vscode.commands.registerCommand("ag2o.restartServer", async () => {
      await session.restart();
      void vscode.window.setStatusBarMessage("Agda language server restarted", 3000);
    }),
    vscode.commands.registerCommand("ag2o.showOutput", () => session.output.show()),
    vscode.commands.registerCommand("ag2o.walkthrough", () =>
      vscode.commands.executeCommand(
        "workbench.action.openWalkthrough",
        "ag2o.agda-oxide#gettingStarted",
        false,
      ),
    ),
    vscode.commands.registerCommand("ag2o.newFile", async () => {
      const document = await vscode.workspace.openTextDocument({
        language: "agda",
        content: sample,
      });
      await vscode.window.showTextDocument(document);
    }),
    vscode.commands.registerCommand("ag2o.infoview.toggle", () => shown.toggle()),
    vscode.commands.registerCommand(
      "ag2o.infoview.reveal",
      (uri: string, position: vscode.Position) =>
        shown.revealAt(
          vscode.Uri.parse(uri),
          new vscode.Position(position.line, position.character),
        ),
    ),
    vscode.commands.registerCommand(
      "ag2o.goal.show",
      async (invocation?: { goal?: string; uri?: string }) => {
        const uri = invocation?.uri === undefined ? undefined : vscode.Uri.parse(invocation.uri);
        const editor =
          uri === undefined ? activeEditor() : await vscode.window.showTextDocument(uri);
        const goal =
          editor && goals.get(editor.document.uri)?.goals.find((g) => g.id === invocation?.goal);
        if (editor !== undefined && goal !== undefined) reveal(editor, goal);
        shown.open();
      },
    ),
    vscode.commands.registerCommand("ag2o.showCommands", () => showCheatSheet()),
    vscode.commands.registerCommand("ag2o.input.cancel", () => input.cancel()),
    vscode.commands.registerCommand("ag2o.goal.next", () => goals.move(1)),
    vscode.commands.registerCommand("ag2o.goal.previous", () => goals.move(-1)),
    vscode.commands.registerCommand("ag2o.load", async () => {
      const editor = activeEditor();
      if (editor === undefined) return;
      if (editor.document.isDirty && !editor.document.isUntitled) await editor.document.save();
      if (session.state === "stopped") await session.start();
      const current = await actions.currentGoals(editor.document);
      shown.open();
      const count = current.length === 1 ? "1 goal" : `${current.length} goals`;
      void vscode.window.setStatusBarMessage(`Agda: loaded, ${count}`, 3000);
    }),
    ...actions.register(activeEditor),
    vscode.workspace.onDidChangeConfiguration((event) => {
      if (
        event.affectsConfiguration("ag2o.server") ||
        event.affectsConfiguration("ag2o.inlayHints")
      ) {
        void vscode.window
          .showInformationMessage("The Agda server settings changed.", "Restart server")
          .then((choice) => (choice === undefined ? undefined : session.restart()));
      }
    }),
  );

  if (vscode.window.activeTextEditor?.document.languageId === "agda") {
    lastAgdaEditor = vscode.window.activeTextEditor;
    autoOpen(shown);
  }
  void session.start();
  return { session, goals, input, infoview: shown };
}

function autoOpen(infoview: Infoview): void {
  if (
    !infoview.visible &&
    vscode.workspace.getConfiguration("ag2o").get<boolean>("infoview.autoOpen") !== false
  ) {
    infoview.open();
  }
}

async function loadServerAbbreviations(session: Session, input: InputMethod): Promise<void> {
  try {
    const table = await session.abbreviations();
    if (
      table !== undefined &&
      typeof table.leader === "string" &&
      typeof table.abbreviations === "object"
    ) {
      input.useServerTable(table.leader, table.abbreviations, table.candidates ?? {});
      session.output.info(
        `Using ${Object.keys(table.abbreviations).length} abbreviations from the server.`,
      );
    }
  } catch (error) {
    session.output.warn(`ag2o/abbreviations failed; using the bundled table: ${String(error)}`);
  }
}

export function deactivate(): void {
  lastAgdaEditor = undefined;
}
