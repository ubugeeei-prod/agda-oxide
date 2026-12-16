// The goal at the cursor: its type and what changed in it, its boundary,
// its context with a filter and per-variable actions, and its constraints.
// The commands on the goal are in the command bar.

import { renderBoundary } from "./boundary_view";
import { diff, entryChanges, removedNames, type EntryChange } from "./diff";
import { renderDisplay, renderRemoved } from "./display";
import { button, h, lineColumn } from "./dom";
import { filterEntries, parseQuery } from "./filter";
import { icon } from "./icons";
import { heading } from "./sections";
import type { ContextEntry, Display, Goal } from "./protocol";
import { renderRows } from "./virtual_list";

export type GoalOptions = {
  baseline?: Goal;
  query: string;
  showHidden: boolean;
  innermostFirst: boolean;
  commands: ReadonlySet<string>;
  readOnly: boolean;
};

export type GoalCallbacks = {
  run(command: string, expression: string | undefined): void;
  reveal(goal: Goal): void;
  scroller: HTMLElement;
};

export type RenderedGoal = {
  element: HTMLElement;
  /** Focus the context row at `index` of the visible rows. */
  focusRow(index: number): void;
  rowCount: number;
};

const typeKey = (entry: ContextEntry) =>
  entry.value ? `${entry.type.text} = ${entry.value.text}` : entry.type.text;

const changeLabel: Record<EntryChange, string | undefined> = {
  added: "new",
  changed: "changed",
  same: undefined,
};

const changedType = (before: Display | undefined, after: Display) => {
  if (!before || before.text === after.text) return undefined;
  return diff(before.text, after.text);
};

export const renderGoal = (
  goal: Goal,
  options: GoalOptions,
  callbacks: GoalCallbacks,
): RenderedGoal => {
  const previousType = goal.previous ?? options.baseline?.type;
  const typeChange = changedType(previousType, goal.type);
  const head = h(
    "header",
    { class: "goal-head" },
    h("h2", {}, h("span", { class: "goal-id" }, `?${goal.id}`)),
    h("span", { class: "where" }, lineColumn(goal.range.start)),
    typeChange &&
      h(
        "span",
        { class: "badge changed", title: "The type changed since the previous state" },
        "changed",
      ),
    button("Go to goal", () => callbacks.reveal(goal), {
      className: "quiet",
      key: "Enter",
      icon: icon("go-to-file"),
      iconOnly: true,
    }),
  );
  const type = h(
    "div",
    { class: "goal-type" },
    h("span", { class: "turnstile", "aria-hidden": "true" }, "⊢"),
    renderDisplay(goal.type, { inserted: typeChange?.inserted }),
  );
  const was =
    typeChange && previousType
      ? h(
          "div",
          { class: "was" },
          h("span", { class: "label" }, "was"),
          renderRemoved(previousType.text, typeChange.deleted),
        )
      : undefined;

  // The context, with its diff against the baseline and the filter.
  const all = goal.context
    .map((entry, index) => ({ entry, index }))
    .filter(({ entry }) => options.showHidden || !entry.hidden);
  const ordered = options.innermostFirst ? [...all].reverse() : all;
  const hiddenCount = goal.context.length - all.length;
  const baseEntries = options.baseline?.context.map((entry) => ({
    name: entry.name,
    text: typeKey(entry),
  }));
  const changes = entryChanges(
    baseEntries,
    goal.context.map((entry) => ({ name: entry.name, text: typeKey(entry) })),
  );
  const baseByName = new Map(options.baseline?.context.map((entry) => [entry.name, entry]) ?? []);
  const query = parseQuery(options.query);
  const matches = filterEntries(
    ordered.map(({ entry }) => ({ name: entry.name, type: typeKey(entry) })),
    query,
  );
  const removed = removedNames(options.baseline?.context, goal.context);
  const canSplit = options.commands.has("ag2o.caseSplit") && !options.readOnly;
  const canGive = options.commands.has("ag2o.give") && !options.readOnly;
  const renderRow = (row: number) => {
    const { index: position, highlight } = matches[row];
    const { entry, index } = ordered[position];
    const change = changes[index];
    const before = change === "changed" ? baseByName.get(entry.name) : undefined;
    const marks = before ? changedType(before.type, entry.type) : undefined;
    const element = h(
      "div",
      {
        class: `entry ${change}${entry.hidden ? " hidden-name" : ""}`,
        role: "listitem",
        tabindex: -1,
        "data-row": row,
        "data-name": entry.name,
        "aria-label": `${entry.name} : ${typeKey(entry)}${changeLabel[change] ? ` (${changeLabel[change]})` : ""}`,
      },
      renderDisplay({ text: entry.name }, { highlight, className: "name" }),
      h("span", { class: "colon" }, entry.kind === "module" ? " module " : " : "),
      renderDisplay(entry.type, { inserted: marks?.inserted }),
      entry.value && h("span", { class: "colon" }, " = "),
      entry.value && renderDisplay(entry.value),
      changeLabel[change] && h("span", { class: `badge ${change}` }, changeLabel[change]),
    );
    if (canSplit || canGive) {
      const actions = h("span", { class: "entry-actions" });
      if (canSplit && entry.kind === "local")
        actions.append(
          button(`Case split on ${entry.name}`, () => callbacks.run("ag2o.caseSplit", entry.name), {
            className: "quiet",
            icon: icon("type-hierarchy"),
            iconOnly: true,
          }),
        );
      if (canGive)
        actions.append(
          button(`Give ${entry.name}`, () => callbacks.run("ag2o.give", entry.name), {
            className: "quiet",
            icon: icon("arrow-right"),
            iconOnly: true,
          }),
        );
      element.append(actions);
    }
    return element;
  };
  const list = h("div", {
    class: "context",
    role: "list",
    "aria-label": "Context",
  });
  const summary = h(
    "div",
    { class: "context-head" },
    heading(
      "Context",
      `${query.length ? `${matches.length} of ${all.length}` : String(all.length)}${hiddenCount ? ` · ${hiddenCount} hidden` : ""}`,
    ),
  );
  const gone =
    removed.length > 0
      ? h("div", { class: "gone" }, "No longer bound: ", removed.join(", "))
      : undefined;

  const constraints =
    goal.constraints && goal.constraints.length > 0
      ? h(
          "section",
          { class: "constraints" },
          heading("Constraints", String(goal.constraints.length)),
          ...goal.constraints.map((constraint) =>
            h("div", { class: "constraint" }, renderDisplay(constraint)),
          ),
        )
      : undefined;
  let boundary: HTMLElement | undefined;
  if (goal.boundary && goal.boundary.length > 0) {
    const faces = goal.boundary.map((face) =>
      h("div", { class: "face-text" }, renderDisplay(face)),
    );
    boundary = h("section", { class: "boundary-section" }, heading("Boundary"));
    const figure = renderBoundary(goal.boundary, (index) => {
      faces.forEach((face, k) => face.classList.toggle("selected", k === index));
      faces[index]?.scrollIntoView({ block: "nearest" });
    });
    if (figure) boundary.append(figure);
    boundary.append(h("div", { class: "faces" }, ...faces));
  }

  const element = h(
    "section",
    { class: "goal", "aria-label": `Goal ?${goal.id}` },
    h("div", { class: "goal-card" }, head, type, was),
    boundary,
    summary,
    list,
    gone,
    constraints,
  );
  const scrollTo = renderRows(
    list,
    { count: matches.length, render: renderRow },
    callbacks.scroller,
  );
  return {
    element,
    rowCount: matches.length,
    focusRow: (index) => scrollTo(index)?.focus(),
  };
};
