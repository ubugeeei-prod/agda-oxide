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
  // The document listens, so keys still work after re-rendering removed
  // the focused element; keys aimed at the rest of the page are left alone.
  document.addEventListener("keydown", (event) => {
    const target = event.target as Node;
    if (target !== document.body && !view.root.contains(target)) return;
    if (event.isComposing || event.keyCode === 229) return;
    if (editable(event.target)) {
      if (event.key !== "Escape") return;
      const field = event.target as HTMLInputElement;
      if (field === view.filter && field.value !== "") {
        field.value = "";
        view.query = "";
        view.render();
      } else field.blur();
      event.preventDefault();
      return;
    }
    if (event.ctrlKey || event.metaKey || event.altKey) return;
    const entry = selectedRow();
    const commands = view.commands;
    const expression = () => view.commandBar.value();
    const goal = goalCommands.find(({ key }) => key === event.key);
    let handled = true;
    switch (event.key) {
      case "/":
        view.filter.focus();
        view.filter.select();
        break;
      case "j":
      case "ArrowDown":
        move(1);
        break;
      case "k":
      case "ArrowUp":
        move(-1);
        break;
      case "Enter": {
        const target = entry && firstDefinition(entry);
        if (target) view.reveal(target);
        else if (!entry && !(event.target as Element).closest("button, li, [role=button]"))
          view.root.querySelector<HTMLButtonElement>(".goal-head button")?.click();
        else handled = false;
        break;
      }
      case "c":
        if (!commands.has("ag2o.caseSplit") || view.viewing !== undefined) handled = false;
        else void view.run("ag2o.caseSplit", entry?.dataset.name ?? expression());
        break;
      case "e":
        view.commandBar.expression.focus();
        break;
      case "t":
        view.tree = !view.tree;
        view.render();
        break;
      case "f":
        folded = !folded;
        for (const display of view.root.querySelectorAll(".goal .display"))
          foldDeeperThan(display, folded ? 1 : Infinity);
        break;
      case "h":
        view.showHidden = !view.showHidden;
        view.render();
        break;
      case "o":
        view.innermostFirst = !view.innermostFirst;
        view.render();
        break;
      case "[":
        view.view((view.viewing ?? view.timeline.length - 1) - 1);
        break;
      case "]":
        view.view((view.viewing ?? view.timeline.length - 1) + 1);
        break;
      case "p":
        view.timeline.toggle(view.viewing ?? view.timeline.length - 1);
        view.render();
        break;
      case "l":
        view.view(undefined);
        break;
      case "?":
        dialog.showModal();
        break;
      default:
        if (goal && commands.has(goal.command) && view.viewing === undefined)
          void view.run(goal.command, expression());
        else handled = false;
    }
    if (handled) event.preventDefault();
  });
};
