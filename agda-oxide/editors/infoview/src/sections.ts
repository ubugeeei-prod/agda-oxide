// The sections below the goal: the expression at the cursor, the checker's
// messages, every goal of the document, and the timeline's goal counts.

import { renderDisplay } from "./display";
import { h, lineColumn, svg } from "./dom";
import type { Diagnostic, Display, Goal, Range } from "./protocol";
import type { Timeline } from "./timeline";
import type { Snapshot } from "./app";

export const renderTerm = (term: { range: Range; type: Display }) =>
  h(
    "section",
    { class: "term", "aria-label": "Expression at the cursor" },
    h("h3", {}, "Expression ", h("span", { class: "where" }, lineColumn(term.range.start))),
    h(
      "div",
      { class: "goal-type" },
      h("span", { class: "turnstile", "aria-hidden": "true" }, ":"),
      renderDisplay(term.type),
    ),
  );

const severities = ["", "error", "warning", "information", "hint"];

export const renderMessages = (
  diagnostics: readonly Diagnostic[],
  messages: readonly { severity: number; text: string }[],
) => {
  if (diagnostics.length === 0 && messages.length === 0) return undefined;
  return h(
    "section",
    { class: "messages", "aria-label": "Messages" },
    h("h3", {}, "Messages"),
    ...diagnostics.map((diagnostic) =>
      h(
        "div",
        { class: `message ${severities[diagnostic.severity ?? 1] ?? "error"}` },
        h("span", { class: "where" }, lineColumn(diagnostic.range.start)),
        h("pre", {}, diagnostic.message),
      ),
    ),
    ...messages.map((message) =>
      h(
        "div",
        { class: `message ${severities[message.severity] ?? "information"}` },
        h("pre", {}, message.text),
      ),
    ),
  );
};

/** Every goal of the document, the one at the cursor marked. */
export const renderGoalList = (
  goals: readonly Goal[],
  current: string | undefined,
  reveal: (goal: Goal) => void,
) => {
  const list = h("ol", { class: "goal-list", "aria-label": "All goals" });
  for (const goal of goals) {
    const item = h(
      "li",
      {
        class: goal.id === current ? "current" : undefined,
        tabindex: -1,
        "data-goal": goal.id,
        "aria-current": goal.id === current ? "true" : undefined,
      },
      h("span", { class: "goal-id" }, `?${goal.id}`),
      h("span", { class: "where" }, lineColumn(goal.range.start)),
      renderDisplay(goal.type, { className: "one-line" }),
    );
    item.addEventListener("click", (event) => {
      if ((event.target as Element).closest("[data-span]")) return;
      reveal(goal);
    });
    item.addEventListener("keydown", (event) => {
      if (event.key === "Enter") reveal(goal);
    });
    list.append(item);
  }
  return h(
    "section",
    { class: "goals" },
    h("h3", {}, "Goals ", h("span", { class: "count" }, String(goals.length))),
    goals.length ? list : h("p", { class: "empty" }, "No open goals in this file."),
  );
};

/** The number of open goals at each state of the timeline: a proof's
    progress at a glance. A click shows that state. */
export const sparkline = (
  timeline: Timeline<Snapshot>,
  shown: number,
  view: (index: number) => void,
) => {
  const width = 120;
  const height = 22;
  const counts = Array.from(
    { length: timeline.length },
    (_, k) => timeline.at(k)!.state.goals?.goals.length ?? 0,
  );
  const top = Math.max(1, ...counts);
  const step = counts.length > 1 ? width / (counts.length - 1) : 0;
  const point = (count: number, k: number) =>
    `${(k * step).toFixed(1)},${(height - 2 - (count / top) * (height - 4)).toFixed(1)}`;
  const chart = svg("svg", {
    class: "spark",
    viewBox: `0 0 ${width} ${height}`,
    role: "img",
    "aria-label": `Open goals over time: ${counts.join(", ")}`,
  });
  chart.append(svg("polyline", { points: counts.map(point).join(" ") }));
  if (counts.length) {
    const [x, y] = point(counts[shown] ?? 0, shown).split(",");
    chart.append(svg("circle", { cx: x, cy: y, r: 2.5 }));
  }
  chart.addEventListener("click", (event) => {
    const box = chart.getBoundingClientRect();
    if (counts.length > 1)
      view(Math.round(((event.clientX - box.left) / box.width) * (counts.length - 1)));
  });
  return chart;
};
