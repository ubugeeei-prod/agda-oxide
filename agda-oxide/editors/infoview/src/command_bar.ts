// The command bar under the panels: the goal's expression and Agda's
// interaction commands. It lives as long as the view, so re-rendering never
// detaches the field while the reader types in it: its text, selection,
// undo history and input method composition survive every update.

import { button, h } from "./dom";
import { icon } from "./icons";
import type { Goal } from "./protocol";

export type Mode = "simplified" | "normalised" | "instantiated" | "headNormal";

/** The interaction commands, by name, with their labels and shortcuts.
    The `primary` ones stay on the bar; the others live in its menu. */
export const goalCommands = [
  { command: "ag2o.give", label: "Give", key: "g", primary: true },
  { command: "ag2o.refine", label: "Refine", key: "r", primary: true },
  { command: "ag2o.caseSplit", label: "Case split", key: "c", primary: true },
  { command: "ag2o.auto", label: "Auto", key: "a", primary: true },
  { command: "ag2o.elaborateAndGive", label: "Elaborate and give", key: "E", primary: false },
  { command: "ag2o.solveOne", label: "Solve", key: "s", primary: false },
  { command: "ag2o.inferType", label: "Infer type", key: "i", primary: false },
  { command: "ag2o.normalize", label: "Normalise", key: "n", primary: false },
  { command: "ag2o.goalTypeAndContext", label: "Goal and context", key: "G", primary: false },
] as const;

const modes = ["simplified", "normalised", "instantiated", "headNormal"] as const;

export class CommandBar {
  readonly element: HTMLFormElement;
  readonly expression: HTMLInputElement;
  mode: Mode = "simplified";
  readonly #buttons = h("span", { class: "buttons" });
  readonly #more: HTMLButtonElement;
  readonly #menu = h("div", { class: "menu", role: "menu", hidden: true });
  readonly #note = h("p", { class: "note", hidden: true });
  readonly #select = h("select", { "aria-label": "Normalisation", title: "Normalisation" });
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
    this.#more = button("More commands", () => this.#toggleMenu(), {
      icon: icon("ellipsis"),
      iconOnly: true,
      className: "quiet",
    });
    this.#more.setAttribute("aria-haspopup", "menu");
    this.#more.setAttribute("aria-expanded", "false");
    this.#menu.addEventListener("keydown", (event) => this.#menuKey(event));
    this.#menu.addEventListener("focusout", (event) => {
      const next = event.relatedTarget as Node | null;
      if (!next || (!this.#menu.contains(next) && next !== this.#more)) this.#closeMenu(false);
    });
    this.element = h(
      "form",
      { class: "actions", "aria-label": "Goal commands", hidden: true },
      h(
        "div",
        { class: "expression-row" },
        icon("arrow-right", "prompt"),
        this.expression,
        h("kbd", { class: "hint", "aria-hidden": "true" }, "↵ give"),
      ),
      h(
        "div",
        { class: "command-row" },
        this.#buttons,
        h("span", { class: "spacer" }),
        this.#select,
        h("span", { class: "more" }, this.#more, this.#menu),
      ),
      this.#note,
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
    this.expression.placeholder = `Expression for ?${goal.id}`;
    this.expression.readOnly = readOnly;
    const available = goalCommands.filter(({ command }) => commands.has(command));
    const signature = `${available.map((c) => c.command).join()}|${readOnly}`;
    if (this.#buttons.dataset.signature !== signature) {
      this.#buttons.dataset.signature = signature;
      // Without Auto, Solve takes its place on the bar.
      const primary = (entry: (typeof available)[number]) =>
        entry.primary || (entry.command === "ag2o.solveOne" && !commands.has("ag2o.auto"));
      const control = (entry: (typeof available)[number], menu: boolean) => {
        const element = button(entry.label, () => this.#run(entry.command, this.value()), {
          key: entry.key,
          className: menu ? "menu-item" : entry.command === "ag2o.give" ? "primary" : "secondary",
        });
        element.dataset.command = entry.command;
        element.disabled = readOnly;
        if (menu) {
          element.setAttribute("role", "menuitem");
          element.tabIndex = -1;
          element.append(h("kbd", { "aria-hidden": "true" }, entry.key));
          element.addEventListener("click", () => this.#closeMenu(true));
        }
        return element;
      };
      this.#buttons.replaceChildren(
        ...available.filter(primary).map((entry) => control(entry, false)),
      );
      const rest = available.filter((entry) => !primary(entry));
      this.#menu.replaceChildren(...rest.map((entry) => control(entry, true)));
      this.#more.hidden = rest.length === 0;
      this.#note.hidden = available.length > 0 && !readOnly;
      this.#note.textContent = readOnly
        ? "Commands act on the live state."
        : "The server offers no goal commands.";
    }
    this.#select.hidden = !available.some(
      ({ command }) => command === "ag2o.normalize" || command === "ag2o.goalTypeAndContext",
    );
  }

  #toggleMenu() {
    if (this.#menu.hidden) {
      this.#menu.hidden = false;
      this.#more.setAttribute("aria-expanded", "true");
      this.#menu.querySelector<HTMLButtonElement>("button:not(:disabled)")?.focus();
    } else this.#closeMenu(true);
  }

  #closeMenu(refocus: boolean) {
    if (this.#menu.hidden) return;
    this.#menu.hidden = true;
    this.#more.setAttribute("aria-expanded", "false");
    if (refocus) this.#more.focus();
  }

  /** Arrows move through the menu, Escape closes it; other keys go on to
      the view's shortcuts. */
  #menuKey(event: KeyboardEvent) {
    const items = [...this.#menu.querySelectorAll<HTMLButtonElement>("button")];
    const at = items.indexOf(document.activeElement as HTMLButtonElement);
    const move = (to: number) => items[(to + items.length) % items.length]?.focus();
    if (event.key === "ArrowDown") move(at + 1);
    else if (event.key === "ArrowUp") move(at - 1);
    else if (event.key === "Home") move(0);
    else if (event.key === "End") move(items.length - 1);
    else if (event.key === "Escape") this.#closeMenu(true);
    else return;
    event.preventDefault();
    event.stopPropagation();
  }
}
