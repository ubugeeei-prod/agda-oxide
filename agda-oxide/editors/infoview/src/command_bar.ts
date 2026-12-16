// The command bar under the panels: the goal's expression and Agda's
// interaction commands. It lives as long as the view, so re-rendering never
// detaches the field while the reader types in it: its text, selection,
// undo history and input method composition survive every update.

import { button, h } from "./dom";
import type { Goal } from "./protocol";

export type Mode = "simplified" | "normalised" | "instantiated" | "headNormal";

/** The interaction commands, by name, with their labels and shortcuts. */
export const goalCommands = [
  { command: "ag2o.give", label: "Give", key: "g" },
  { command: "ag2o.refine", label: "Refine", key: "r" },
  { command: "ag2o.elaborateAndGive", label: "Elaborate", key: "E" },
  { command: "ag2o.caseSplit", label: "Case split", key: "c" },
  { command: "ag2o.auto", label: "Auto", key: "a" },
  { command: "ag2o.solveOne", label: "Solve", key: "s" },
  { command: "ag2o.inferType", label: "Infer type", key: "i" },
  { command: "ag2o.normalize", label: "Normalise", key: "n" },
  { command: "ag2o.goalTypeAndContext", label: "Goal & context", key: "G" },
] as const;

const modes = ["simplified", "normalised", "instantiated", "headNormal"] as const;

export class CommandBar {
  readonly element: HTMLFormElement;
  readonly expression: HTMLInputElement;
  mode: Mode = "simplified";
  readonly #buttons = h("span", { class: "buttons" });
  readonly #select = h("select", { "aria-label": "Normalisation" });
  #goal: string | undefined;

  constructor(run: (command: string, expression: string | undefined) => void) {
    this.expression = h("input", {
      type: "text",
      class: "expression",
      spellcheck: "false",
      autocomplete: "off",
      autocapitalize: "off",
      "aria-label": "Expression for the goal",
    });
    for (const mode of modes) this.#select.append(h("option", { value: mode }, mode));
    this.#select.addEventListener("change", () => {
      this.mode = this.#select.value as Mode;
    });
    this.element = h(
      "form",
      { class: "actions", "aria-label": "Goal commands", hidden: true },
      this.expression,
      this.#buttons,
      this.#select,
    );
    this.element.addEventListener("submit", (event) => {
      event.preventDefault();
      const give = this.#buttons.querySelector<HTMLButtonElement>(
        "button[data-command='ag2o.give']",
      );
      if (give && !give.disabled) run("ag2o.give", this.value());
    });
    this.#run = run;
  }

  readonly #run: (command: string, expression: string | undefined) => void;

  /** The expression, or `undefined` for the goal's own contents. */
  value() {
    return this.expression.value || undefined;
  }

  /** Show the commands of `goal`, identified by `key` across versions. A
      new goal resets the expression to its contents; the same goal keeps
      what the reader typed. */
  update(goal: Goal | undefined, key: string, commands: ReadonlySet<string>, readOnly: boolean) {
    this.element.hidden = goal === undefined;
    if (!goal) return;
    // Never replace text the reader is typing.
    if (key !== this.#goal && document.activeElement !== this.expression) {
      this.#goal = key;
      this.expression.value = goal.contents ?? "";
    }
    this.expression.placeholder = `expression for ?${goal.id}`;
    this.expression.readOnly = readOnly;
    const available = goalCommands.filter(({ command }) => commands.has(command));
    const signature = `${available.map((c) => c.command).join()}|${readOnly}`;
    if (this.#buttons.dataset.signature !== signature) {
      this.#buttons.dataset.signature = signature;
      this.#buttons.replaceChildren(
        ...available.map(({ command, label, key: shortcut }) => {
          const control = button(label, () => this.#run(command, this.value()), {
            key: shortcut,
            className: command === "ag2o.give" ? "primary" : undefined,
          });
          control.dataset.command = command;
          control.disabled = readOnly;
          return control;
        }),
      );
      if (available.length === 0 || readOnly)
        this.#buttons.append(
          h(
            "span",
            { class: "note" },
            readOnly ? "Commands act on the live state." : "The server offers no goal commands.",
          ),
        );
    }
    this.#select.hidden = !available.some(
      ({ command }) => command === "ag2o.normalize" || command === "ag2o.goalTypeAndContext",
    );
  }
}
