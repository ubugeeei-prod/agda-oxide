// **Agda: Commands and keys**: every command with Agda's chord and the
// keys that work on every platform, in a list that runs the one picked.

import * as vscode from "vscode";
import { goalCommands } from "./commands";

type Entry = { command: string; title: string; icon: string; chord?: string; keys?: string };

const mac = process.platform === "darwin";
const quickFix = mac ? "⌘." : "Ctrl+.";

/** Agda's chords in Emacs notation, from the VS Code ones. */
const emacs = (key: string) =>
  key
    .split(" ")
    .map((part) => part.replace(/^ctrl\+/, "C-").replace("space", "SPC"))
    .join(" ");

const icons: Record<string, string> = {
  "ag2o.goal.typeAndContext": "symbol-type-parameter",
  "ag2o.goal.give": "arrow-right",
  "ag2o.goal.refine": "debug-step-into",
  "ag2o.goal.elaborateAndGive": "wand",
  "ag2o.goal.caseSplit": "type-hierarchy",
  "ag2o.goal.auto": "sparkle",
  "ag2o.goal.inferType": "symbol-namespace",
  "ag2o.goal.normalize": "symbol-operator",
};

export function cheatSheet(): Entry[] {
  return [
    {
      command: "ag2o.load",
      title: "Check file",
      icon: "check-all",
      chord: "C-c C-l",
      keys: "Save",
    },
    {
      command: "ag2o.goal.next",
      title: "Next goal",
      icon: "arrow-down",
      chord: "C-c C-f",
      keys: "F7 · Tab in an empty goal",
    },
    {
      command: "ag2o.goal.previous",
      title: "Previous goal",
      icon: "arrow-up",
      chord: "C-c C-b",
      keys: "Shift+F7 · Shift+Tab in an empty goal",
    },
    ...goalCommands.map((command) => ({
      command: command.id,
      title: command.title,
      icon: icons[command.id] ?? "symbol-event",
      chord: emacs(command.key),
      keys: `${quickFix} in a goal`,
    })),
    {
      command: "ag2o.infoview.toggle",
      title: "Toggle infoview",
      icon: "open-preview",
      chord: "C-c C-i",
      keys: "Status bar · editor title",
    },
    {
      command: "ag2o.input.pick",
      title: "Insert Unicode symbol",
      icon: "symbol-key",
      chord: "C-c C-u",
      keys: "\\ then an abbreviation",
    },
    {
      command: "ag2o.restartServer",
      title: "Restart language server",
      icon: "debug-restart",
      chord: "C-c C-x",
    },
    { command: "ag2o.walkthrough", title: "Get started", icon: "book" },
  ];
}

export async function showCheatSheet(): Promise<void> {
  const chords = vscode.workspace.getConfiguration("ag2o").get<string>("keybindings.agdaMode");
  const bound = chords === "always" || (chords !== "never" && mac);
  type Item = vscode.QuickPickItem & { command?: string };
  const items: Item[] = cheatSheet().map((entry) => ({
    label: `$(${entry.icon}) ${entry.title}`,
    description: [entry.chord && (bound ? entry.chord : `${entry.chord} (off)`), entry.keys]
      .filter(Boolean)
      .join("  ·  "),
    command: entry.command,
  }));
  items.push(
    { label: "", kind: vscode.QuickPickItemKind.Separator },
    {
      label: "$(keyboard) Change the keys…",
      description: bound
        ? "Agda's chords are on"
        : "Turn Agda's chords on with ag2o.keybindings.agdaMode",
      command: "ag2o.openKeybindings",
    },
  );
  const choice = await vscode.window.showQuickPick(items, {
    title: "Agda: Commands and keys",
    placeHolder: "Run a command, or read its keys",
    matchOnDescription: true,
  });
  if (choice?.command === "ag2o.openKeybindings") {
    await vscode.commands.executeCommand("workbench.action.openGlobalKeybindings", "ag2o.");
  } else if (choice?.command !== undefined) {
    await vscode.commands.executeCommand(choice.command);
  }
}
