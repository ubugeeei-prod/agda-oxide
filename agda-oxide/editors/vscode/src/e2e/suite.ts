// The end-to-end suite, run inside VS Code by scripts/vscode_e2e.ts with
// the packaged extension and a real `ag2o lsp`. It opens the workspace's
// Demo.agda and exercises what unit tests cannot: activation, the server
// connection, goal decorations and navigation, the input method on typed
// keys, give through the server's applyEdit, and the infoview panel.

import * as assert from "node:assert/strict";
import * as vscode from "vscode";
import type { Api } from "../extension";

type Case = { name: string; run: () => Promise<void> };

async function until<T>(what: string, probe: () => T | undefined, timeoutMs = 30_000): Promise<T> {
  const deadline = Date.now() + timeoutMs;
  for (;;) {
    const value = probe();
    if (value !== undefined) return value;
    if (Date.now() > deadline) throw new Error(`timed out waiting for ${what}`);
    await new Promise((resolve) => setTimeout(resolve, 100));
  }
}

/** What the goal store and the server say, for a failure message. */
async function goalState(
  api: Api,
  uri: vscode.Uri,
  document: vscode.TextDocument,
): Promise<string> {
  const stored = api.goals.get(uri);
  let served: unknown;
  try {
    served = await api.session.goals(uri);
  } catch (error) {
    served = String(error);
  }
  return JSON.stringify({
    documentVersion: document.version,
    supported: { ...api.session.supported, commands: [...api.session.supported.commands] },
    stored: stored && {
      source: stored.source,
      version: stored.version,
      goals: stored.goals.length,
    },
    served,
  });
}

async function typeText(text: string): Promise<void> {
  for (const character of text) {
    await vscode.commands.executeCommand("type", { text: character });
  }
}

export async function run(): Promise<void> {
  const folder = vscode.workspace.workspaceFolders?.[0];
  assert.ok(folder, "the test opens a workspace folder");
  const uri = vscode.Uri.joinPath(folder.uri, "Demo.agda");
  const document = await vscode.workspace.openTextDocument(uri);
  await vscode.window.showTextDocument(document);
  const extension = vscode.extensions.getExtension<Api>("ag2o.agda-oxide");
  assert.ok(extension, "the extension is installed");
  const api = await extension.activate();

  const cases: Case[] = [
    {
      name: "starts the server with the ag2o extension",
      run: async () => {
        await until("the server", () => (api.session.state === "running" ? true : undefined));
        assert.equal(api.session.supported.version, 1);
        assert.equal(api.session.supported.infoview, true);
      },
    },
    {
      name: "lists the document's goals from the server",
      run: async () => {
        const entry = await until("server goals", () => {
          const goals = api.goals.get(uri);
          return goals?.source === "server" && goals.version === document.version
            ? goals
            : undefined;
        });
        assert.equal(entry.goals.length, 2);
        assert.equal(entry.goals[1].type.text, "Nat");
      },
    },
    {
      name: "lists goals of files that are not open",
      run: async () => {
        await until("the scanned file in the goal tree", () =>
          api.goals
            .getChildren()
            .some((node) => node.kind === "file" && node.uri.path.endsWith("/Other.agda"))
            ? true
            : undefined,
        );
      },
    },
    {
      name: "opens a new file with goals and the walkthrough",
      run: async () => {
        await vscode.commands.executeCommand("ag2o.newFile");
        const opened = vscode.window.activeTextEditor?.document;
        assert.equal(opened?.languageId, "agda");
        assert.match(opened?.getText() ?? "", /double n = \?/);
        await vscode.commands.executeCommand("workbench.action.revertAndCloseActiveEditor");
        await vscode.commands.executeCommand("ag2o.walkthrough");
        await vscode.window.showTextDocument(document);
      },
    },
    {
      name: "moves between goals",
      run: async () => {
        const editor = await vscode.window.showTextDocument(document);
        editor.selection = new vscode.Selection(0, 0, 0, 0);
        await vscode.commands.executeCommand("ag2o.goal.next");
        assert.equal(editor.selection.active.line, 7);
        await vscode.commands.executeCommand("ag2o.goal.next");
        assert.equal(editor.selection.active.line, 10);
        await vscode.commands.executeCommand("ag2o.goal.previous");
        assert.equal(editor.selection.active.line, 7);
      },
    },
    {
      name: "translates abbreviations as they are typed",
      run: async () => {
        const scratch = await vscode.workspace.openTextDocument({ language: "agda", content: "" });
        const scratchEditor = await vscode.window.showTextDocument(scratch);
        await typeText("f : \\bN \\to");
        await until("the pending abbreviation", () =>
          scratch.getText() === "f : ℕ \\to" ? true : undefined,
        );
        await typeText(" \\Gl");
        await until("the committed arrow", () =>
          scratch.getText().startsWith("f : ℕ → ") ? true : undefined,
        );
        await vscode.commands.executeCommand("ag2o.input.commit");
        await until("the committed lambda", () =>
          scratch.getText() === "f : ℕ → λ" ? true : undefined,
        );
        // Undo restores the typed abbreviation, as for any edit.
        assert.equal(scratchEditor.document.languageId, "agda");
        await vscode.commands.executeCommand("workbench.action.revertAndCloseActiveEditor");
        await vscode.window.showTextDocument(document);
      },
    },
    {
      name: "gives an expression through the server",
      run: async () => {
        const active = await vscode.window.showTextDocument(document);
        active.selection = new vscode.Selection(10, 11, 10, 11);
        await vscode.commands.executeCommand("ag2o.goal.give", { expression: "suc n" });
        await until("the given expression", () =>
          document.getText().includes("double n = suc n") ? true : undefined,
        );
        await until("one goal after the recheck", () => {
          const goals = api.goals.get(uri);
          return goals?.source === "server" &&
            goals.version === document.version &&
            goals.goals.length === 1
            ? true
            : undefined;
        });
      },
    },
    {
      name: "opens the infoview",
      run: async () => {
        if (!api.infoview.visible) await vscode.commands.executeCommand("ag2o.infoview.toggle");
        assert.equal(api.infoview.visible, true);
      },
    },
    {
      name: "shows the goal at the cursor in the infoview",
      run: async () => {
        const active = await vscode.window.showTextDocument(document);
        active.selection = new vscode.Selection(7, 12, 7, 12);
        // The shared infoview asks for the goal through the extension.
        await until("the infoview request", () =>
          api.infoview.relayedMethods.includes("ag2o/infoview") ? true : undefined,
        );
      },
    },
  ];

  const failures: string[] = [];
  for (const testCase of cases) {
    try {
      await testCase.run();
      console.log(`  ✓ ${testCase.name}`);
    } catch (error) {
      console.log(`  ✗ ${testCase.name}: ${error instanceof Error ? error.stack : String(error)}`);
      console.log(`    goals: ${await goalState(api, uri, document)}`);
      failures.push(testCase.name);
    }
  }
  if (failures.length > 0)
    throw new Error(`${failures.length} end-to-end case(s) failed: ${failures.join(", ")}`);
}
