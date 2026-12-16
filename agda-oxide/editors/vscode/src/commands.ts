// The Agda-mode commands: each VS Code command, its Emacs chord, and the
// protocol command it sends. package.json's `keybindings` are checked
// against this table by commands_test.ts.

import type { NormalizationMode, ProtocolCommand } from "./protocol";

/**
 * Where a command's expression comes from:
 * - `required`: the goal's contents, or else an input box;
 * - `optional`: the goal's contents, possibly empty;
 * - `none`: the command takes no expression.
 */
export type ExpressionSource = "required" | "optional" | "none";

export type GoalCommand = {
  /** The VS Code command. */
  id: string;
  title: string;
  /** Agda's Emacs chord, in VS Code notation. */
  key: string;
  /** Protocol commands to try in order; the first the server supports wins. */
  protocol: readonly ProtocolCommand[];
  /** `edit` commands change the document; `query` commands print a result. */
  kind: "edit" | "query";
  expression: ExpressionSource;
  prompt?: string;
  mode?: NormalizationMode;
};

export const goalCommands: readonly GoalCommand[] = [
  {
    id: "ag2o.goal.typeAndContext",
    title: "Goal type and context",
    key: "ctrl+c ctrl+,",
    protocol: ["ag2o.goalTypeAndContext"],
    kind: "query",
    expression: "none",
    mode: "simplified",
  },
  {
    id: "ag2o.goal.give",
    title: "Give",
    key: "ctrl+c ctrl+space",
    protocol: ["ag2o.give"],
    kind: "edit",
    expression: "required",
    prompt: "Expression to give",
  },
  {
    id: "ag2o.goal.refine",
    title: "Refine",
    key: "ctrl+c ctrl+r",
    protocol: ["ag2o.refine"],
    kind: "edit",
    expression: "optional",
  },
  {
    id: "ag2o.goal.elaborateAndGive",
    title: "Elaborate and give",
    key: "ctrl+c ctrl+m",
    protocol: ["ag2o.elaborateAndGive"],
    kind: "edit",
    expression: "required",
    prompt: "Expression to elaborate and give",
    mode: "normalised",
  },
  {
    id: "ag2o.goal.caseSplit",
    title: "Case split",
    key: "ctrl+c ctrl+c",
    protocol: ["ag2o.caseSplit"],
    kind: "edit",
    expression: "required",
    prompt: "Pattern variables to case split on (leave empty to bind the arguments)",
  },
  {
    id: "ag2o.goal.auto",
    title: "Auto",
    key: "ctrl+c ctrl+a",
    protocol: ["ag2o.auto", "ag2o.solveOne"],
    kind: "edit",
    expression: "optional",
  },
  {
    id: "ag2o.goal.inferType",
    title: "Infer type",
    key: "ctrl+c ctrl+d",
    protocol: ["ag2o.inferType"],
    kind: "query",
    expression: "required",
    prompt: "Expression to type",
    mode: "simplified",
  },
  {
    id: "ag2o.goal.normalize",
    title: "Compute normal form",
    key: "ctrl+c ctrl+n",
    protocol: ["ag2o.normalize"],
    kind: "query",
    expression: "required",
    prompt: "Expression to normalise",
    mode: "normalised",
  },
];

export type Binding = { command: string; key: string; when: string };

// Agda-mode chords never shadow a platform key. On macOS Ctrl+C is free, so
// `auto` binds the chords there; on Linux and Windows Ctrl+C copies the
// line even without a selection, so the chords need `always`. With a
// selection, Ctrl+C keeps copying either way. Only Agda editors see them.
const agdaMode =
  "editorTextFocus && editorLangId == agda && config.ag2o.keybindings.agdaMode != never && " +
  "(isMac || config.ag2o.keybindings.agdaMode == always)";
export const chord = `${agdaMode} && !editorHasSelection`;

/** The keybindings package.json must contribute, in order. */
export function bindings(): Binding[] {
  return [
    { command: "ag2o.load", key: "ctrl+c ctrl+l", when: chord },
    ...goalCommands.map((command) => ({ command: command.id, key: command.key, when: chord })),
    { command: "ag2o.goal.next", key: "ctrl+c ctrl+f", when: chord },
    { command: "ag2o.goal.previous", key: "ctrl+c ctrl+b", when: chord },
    { command: "ag2o.restartServer", key: "ctrl+c ctrl+x", when: chord },
    { command: "ag2o.infoview.toggle", key: "ctrl+c ctrl+i", when: chord },
    { command: "ag2o.input.pick", key: "ctrl+c ctrl+u", when: chord },
  ];
}

/** The first protocol command of `command` that `supported` contains. */
export function protocolFor(
  command: GoalCommand,
  supported: ReadonlySet<string>,
): ProtocolCommand | undefined {
  return command.protocol.find((name) => supported.has(name));
}
