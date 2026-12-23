// Keyboard-first navigation. Shortcuts are single unmodified keys outside
// text fields. Inside a field, every key keeps its platform meaning (word
// movement with Option or Ctrl and the arrows, Home and End, word deletion,
// selection, undo, IME composition); only Escape leaves the field.

import type { Infoview } from "./app";
import { foldDeeperThan } from "./display";
import { h } from "./dom";
import { goalCommands } from "./command_bar";
import { firstDefinition } from "./names";

export const shortcuts: [string, string][] = [
  ["/", "Filter the context"],
  ["j / ↓, k / ↑", "Next or previous context entry"],
  ["Enter", "Go to the goal, or to the definition in the entry's type"],
  ["c", "Case split on the selected entry"],
  ["e", "Edit the goal's expression"],
  ...goalCommands.map(({ key, label }): [string, string] => [key, label]),
  ["t", "Terms as trees"],
  ["f", "Fold deep brackets, or unfold them"],
  ["h", "Show inaccessible names"],
  ["o", "Innermost or outermost entry first"],
  ["[ and ]", "Previous or next state of the timeline"],
  ["p", "Pin the state shown"],
  ["l", "Back to the live state"],
  ["Escape", "Leave a field, clear the filter"],
  ["?", "This help"],
];

const editable = (target: EventTarget | null) => {
  if (!(target instanceof HTMLElement)) return false;
  if (target.isContentEditable) return true;
  if (target instanceof HTMLTextAreaElement || target instanceof HTMLSelectElement) return true;
  return (
    target instanceof HTMLInputElement &&
    !["button", "checkbox", "radio", "range"].includes(target.type)
  );
};

const helpDialog = () => {
  const close = h("button", { type: "button", class: "primary" }, "Close");
  const dialog = h(
    "dialog",
    { class: "help", "aria-label": "Keyboard shortcuts" },
    h("h2", {}, "Keyboard"),
    h(
      "dl",
      {},
      ...shortcuts.flatMap(([key, text]) => [h("dt", {}, h("kbd", {}, key)), h("dd", {}, text)]),
    ),
    h(
      "p",
      { class: "note" },
      "Names: click goes to the definition. With exploring: ⌥-click normalises, ⇧-click shows implicit arguments, ⌘/Ctrl-click unfolds. Click a bracket to fold it.",
    ),
    close,
  );
  close.addEventListener("click", () => dialog.close());
  return dialog;
};

/** Escape clears the filter's text, and otherwise leaves the field. */
const escapeField = (view: Infoview, field: HTMLInputElement) => {
  if (field === view.filter && field.value !== "") {
    field.value = "";
    view.query = "";
    view.render();
  } else field.blur();
};

export const installKeys = (view: Infoview) => {
  const dialog = helpDialog();
  view.root.append(dialog);
  let row = -1;
  let folded = false;
  const move = (delta: number) => {
    const goal = view.goalView;
    if (!goal || goal.rowCount === 0) return;
    // Without a focused entry, start from the first or the last.
    if (!selectedRow()) row = -1;
    row = Math.max(
      0,
      Math.min(goal.rowCount - 1, (row < 0 && delta < 0 ? goal.rowCount : row) + delta),
    );
    goal.focusRow(row);
  };
  const selectedRow = () => document.activeElement?.closest<HTMLElement>(".entry");
  view.root.addEventListener("focusin", (event) => {
    const entry = (event.target as Element).closest<HTMLElement>(".entry");
    if (entry) row = Number(entry.dataset.row);
  });
  /** Run the key's command, and tell whether it has one here. */
  const press = (key: string, target: Element): boolean => {
    const entry = selectedRow();
    const expression = () => view.commandBar.value();
    const live = view.viewing === undefined;
    const shown = view.viewing ?? view.timeline.length - 1;
    switch (key) {
      case "/":
        view.filter.focus();
        view.filter.select();
        return true;
      case "j":
      case "ArrowDown":
        move(1);
        return true;
      case "k":
      case "ArrowUp":
        move(-1);
        return true;
      case "Enter": {
        const definition = entry && firstDefinition(entry);
        if (definition) view.reveal(definition);
        else if (!entry && !target.closest("button, li, [role=button]"))
          view.root.querySelector<HTMLButtonElement>(".goal-head button")?.click();
        else return false;
        return true;
      }
      case "c":
        if (!view.commands.has("ag2o.caseSplit") || !live) return false;
        void view.run("ag2o.caseSplit", entry?.dataset.name ?? expression());
        return true;
      case "e":
        view.commandBar.expression.focus();
        return true;
      case "t":
        view.tree = !view.tree;
        view.render();
        return true;
      case "f":
        folded = !folded;
        for (const display of view.root.querySelectorAll(".goal .display"))
          foldDeeperThan(display, folded ? 1 : Infinity);
        return true;
      case "h":
        view.showHidden = !view.showHidden;
        view.render();
        return true;
      case "o":
        view.innermostFirst = !view.innermostFirst;
        view.render();
        return true;
      case "[":
        view.view(shown - 1);
        return true;
      case "]":
        view.view(shown + 1);
        return true;
      case "p":
        view.timeline.toggle(shown);
        view.render();
        return true;
      case "l":
        view.view(undefined);
        return true;
      case "?":
        dialog.showModal();
        return true;
      default: {
        const goal = goalCommands.find((command) => command.key === key);
        if (!goal || !view.commands.has(goal.command) || !live) return false;
        void view.run(goal.command, expression());
        return true;
      }
    }
  };
  // The document listens, so keys still work after re-rendering removed
  // the focused element; keys aimed at the rest of the page are left alone.
  document.addEventListener("keydown", (event) => {
    const target = event.target as Node;
    if (target !== document.body && !view.root.contains(target)) return;
    if (event.isComposing || event.keyCode === 229) return;
    if (editable(event.target)) {
      if (event.key !== "Escape") return;
      escapeField(view, event.target as HTMLInputElement);
      event.preventDefault();
      return;
    }
    if (event.ctrlKey || event.metaKey || event.altKey) return;
    if (press(event.key, event.target as Element)) event.preventDefault();
  });
};
