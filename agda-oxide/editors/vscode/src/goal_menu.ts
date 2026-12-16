// Which goal commands the editor offers where, free of the `vscode` module
// so the tests can run it: the code lens row above a goal and the quick
// fixes inside one. Every entry names a VS Code command of the extension
// and is offered only when the server implements the protocol command.

import { goalCommands, protocolFor } from "./commands";
import type { Goal, Range } from "./protocol";

export type Fill = { text: string; replacement?: string; cost?: number };
export type FillsResult = { version: number; range?: Range; fills: Fill[] };

export type MenuAction = {
  title: string;
  command: string;
  tooltip?: string;
  expression?: string;
  preferred?: boolean;
};

const available = (id: string, supported: ReadonlySet<string>) => {
  const command = goalCommands.find((candidate) => candidate.id === id);
  return command !== undefined && protocolFor(command, supported) !== undefined;
};

/** At most this many fills become quick fixes. */
export const quickFills = 3;

const short = (text: string, limit = 40) =>
  text.length <= limit ? text : `${text.slice(0, limit - 1)}…`;

/**
 * The lens row of a goal. The first goal of a line gets its id and the
 * frequent commands; a later goal on the same line only its id, so one row
 * never repeats a command for different goals.
 */
export function lensActions(
  goal: Goal,
  supported: ReadonlySet<string>,
  first: boolean,
): MenuAction[] {
  const id = `?${goal.id}`;
  const actions: MenuAction[] = [
    {
      title: first ? `$(target) ${id}` : id,
      command: "ag2o.goal.show",
      tooltip: `Show ${id} in the infoview`,
    },
  ];
  if (!first) return actions;
  const offer = (vscodeCommand: string, title: string, tooltip: string) => {
    if (available(vscodeCommand, supported))
      actions.push({ title, command: vscodeCommand, tooltip });
  };
  offer("ag2o.goal.auto", "Auto", `Search for a term that fills ${id}`);
  offer(
    "ag2o.goal.give",
    "Give",
    goal.contents ? `Give ${short(goal.contents)} to ${id}` : `Give an expression to ${id}`,
  );
  offer("ag2o.goal.refine", "Refine", `Refine ${id}`);
  offer("ag2o.goal.caseSplit", "Split", `Case split in ${id}`);
  offer("ag2o.goal.typeAndContext", "Type", `The type and context of ${id}`);
  return actions;
}

/** The quick fixes inside a goal: checked fills first, then the commands. */
export function quickActions(
  goal: Goal,
  supported: ReadonlySet<string>,
  fills: FillsResult | undefined,
): MenuAction[] {
  const id = `?${goal.id}`;
  const contents = goal.contents?.trim() ?? "";
  const actions: MenuAction[] = [];
  if (available("ag2o.goal.give", supported)) {
    for (const [index, fill] of (fills?.fills ?? []).slice(0, quickFills).entries())
      actions.push({
        title: `Fill ${id} with ${short(fill.text)}`,
        command: "ag2o.goal.give",
        expression: fill.text,
        preferred: index === 0,
      });
  }
  const offer = (vscodeCommand: string, title: string, expression?: string) => {
    if (available(vscodeCommand, supported))
      actions.push({ title, command: vscodeCommand, expression });
  };
  if (contents !== "") offer("ag2o.goal.give", `Give ${short(contents)}`, contents);
  offer(
    "ag2o.goal.refine",
    contents === "" ? `Refine ${id}` : `Refine ${id} with ${short(contents)}`,
  );
  offer("ag2o.goal.auto", `Auto: search for a term for ${id}`);
  offer(
    "ag2o.goal.caseSplit",
    contents === "" ? `Case split in ${id}…` : `Case split on ${short(contents)}`,
  );
  offer("ag2o.goal.typeAndContext", `Show the type and context of ${id}`);
  if (contents !== "") {
    offer("ag2o.goal.inferType", `Infer the type of ${short(contents)}`, contents);
    offer("ag2o.goal.normalize", `Normalise ${short(contents)}`, contents);
  }
  return actions;
}
