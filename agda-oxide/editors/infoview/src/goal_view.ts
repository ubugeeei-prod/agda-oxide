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

const present = <T>(items: readonly T[] | undefined): items is readonly T[] =>
  items !== undefined && items.length > 0;

/** The goal's number, place and type, with what the type was before. */
const renderHead = (goal: Goal, options: GoalOptions, callbacks: GoalCallbacks) => {
  const previousType = goal.previous ?? options.baseline?.type;
  const change = changedType(previousType, goal.type);
  const head = h(
    "header",
    { class: "goal-head" },
    h("h2", {}, h("span", { class: "goal-id" }, `?${goal.id}`)),
    h("span", { class: "where" }, lineColumn(goal.range.start)),
    change &&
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
    renderDisplay(goal.type, { inserted: change?.inserted }),
  );
  const was =
    change && previousType
      ? h(
          "div",
          { class: "was" },
          h("span", { class: "label" }, "was"),
          renderRemoved(previousType.text, change.deleted),
        )
      : undefined;
  return h("div", { class: "goal-card" }, head, type, was);
};

/** The buttons that act on a variable of the context, if any may. */
const entryActions = (entry: ContextEntry, options: GoalOptions, callbacks: GoalCallbacks) => {
  const available = (command: string) => options.commands.has(command) && !options.readOnly;
  const canSplit = available("ag2o.caseSplit");
  const canGive = available("ag2o.give");
  if (!canSplit && !canGive) return undefined;
  const action = (label: string, command: string, glyph: Parameters<typeof icon>[0]) =>
    button(label, () => callbacks.run(command, entry.name), {
      className: "quiet",
      icon: icon(glyph),
      iconOnly: true,
    });
  return h(
    "span",
    { class: "entry-actions" },
    canSplit &&
      entry.kind === "local" &&
      action(`Case split on ${entry.name}`, "ag2o.caseSplit", "type-hierarchy"),
    canGive && action(`Give ${entry.name}`, "ag2o.give", "arrow-right"),
  );
};

/** The context, with its diff against the baseline and the filter. */
const renderContext = (goal: Goal, options: GoalOptions, callbacks: GoalCallbacks) => {
  const all = goal.context
    .map((entry, index) => ({ entry, index }))
    .filter(({ entry }) => options.showHidden || !entry.hidden);
  const ordered = options.innermostFirst ? [...all].reverse() : all;
  const hiddenCount = goal.context.length - all.length;
  const keyed = (entry: ContextEntry) => ({ name: entry.name, text: typeKey(entry) });
  const baseline = options.baseline?.context;
  const changes = entryChanges(baseline?.map(keyed), goal.context.map(keyed));
  const baseByName = new Map(baseline?.map((entry) => [entry.name, entry]) ?? []);
  const query = parseQuery(options.query);
  const matches = filterEntries(
    ordered.map(({ entry }) => ({ name: entry.name, type: typeKey(entry) })),
    query,
  );

  const renderRow = (row: number) => {
    const { index: position, highlight } = matches[row];
    const { entry, index } = ordered[position];
    const change = changes[index];
    const label = changeLabel[change];
    const before = change === "changed" ? baseByName.get(entry.name) : undefined;
    const marks = before ? changedType(before.type, entry.type) : undefined;
    return h(
      "div",
      {
        class: `entry ${change}${entry.hidden ? " hidden-name" : ""}`,
        role: "listitem",
        tabindex: -1,
        "data-row": row,
        "data-name": entry.name,
        "aria-label": `${entry.name} : ${typeKey(entry)}${label ? ` (${label})` : ""}`,
      },
      renderDisplay({ text: entry.name }, { highlight, className: "name" }),
      h("span", { class: "colon" }, entry.kind === "module" ? " module " : " : "),
      renderDisplay(entry.type, { inserted: marks?.inserted }),
      entry.value && h("span", { class: "colon" }, " = "),
      entry.value && renderDisplay(entry.value),
      label && h("span", { class: `badge ${change}` }, label),
      entryActions(entry, options, callbacks),
    );
  };

  const shown = query.length ? `${matches.length} of ${all.length}` : String(all.length);
  const summary = h(
    "div",
    { class: "context-head" },
    heading("Context", `${shown}${hiddenCount ? ` · ${hiddenCount} hidden` : ""}`),
  );
  const list = h("div", { class: "context", role: "list", "aria-label": "Context" });
  const removed = removedNames(baseline, goal.context);
  const gone =
    removed.length > 0 && h("div", { class: "gone" }, "No longer bound: ", removed.join(", "));
  return { parts: [summary, list, gone], list, count: matches.length, renderRow };
};

const renderConstraints = (constraints: Goal["constraints"]) =>
  present(constraints) &&
  h(
    "section",
    { class: "constraints" },
    heading("Constraints", String(constraints.length)),
    ...constraints.map((constraint) =>
      h("div", { class: "constraint" }, renderDisplay(constraint)),
    ),
  );

/** The boundary's figure, when it has one, and its faces as text. */
const renderFaces = (boundary: Goal["boundary"]) => {
  if (!present(boundary)) return undefined;
  const faces = boundary.map((face) => h("div", { class: "face-text" }, renderDisplay(face)));
  const figure = renderBoundary(boundary, (index) => {
    faces.forEach((face, k) => face.classList.toggle("selected", k === index));
    faces[index]?.scrollIntoView({ block: "nearest" });
  });
  return h(
    "section",
    { class: "boundary-section" },
    heading("Boundary"),
    figure,
    h("div", { class: "faces" }, ...faces),
  );
};

export const renderGoal = (
  goal: Goal,
  options: GoalOptions,
  callbacks: GoalCallbacks,
): RenderedGoal => {
  const context = renderContext(goal, options, callbacks);
  const element = h(
    "section",
    { class: "goal", "aria-label": `Goal ?${goal.id}` },
    renderHead(goal, options, callbacks),
    renderFaces(goal.boundary),
    ...context.parts,
    renderConstraints(goal.constraints),
  );
  const scrollTo = renderRows(
    context.list,
    { count: context.count, render: context.renderRow },
    callbacks.scroller,
  );
  return {
    element,
    rowCount: context.count,
    focusRow: (index) => scrollTo(index)?.focus(),
  };
};
