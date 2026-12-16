// The sections below the goal: the expression at the cursor, the checker's
// messages, every goal of the document, and the timeline's goal counts.

import { renderDisplay } from "./display";
import { h, lineColumn, svg } from "./dom";
import { icon, type IconName } from "./icons";
import type { Diagnostic, Display, Goal, Range } from "./protocol";
import type { Timeline } from "./timeline";
import type { Snapshot } from "./app";

/** A section heading: its title, and a count or location after it. */
export const heading = (title: string, after?: string | Node, iconName?: IconName) =>
  h(
    "h3",
    {},
    iconName && icon(iconName),
    h("span", { class: "title" }, title),
    after !== undefined && after !== "" && h("span", { class: "count" }, after),
  );

export const renderTerm = (term: { range: Range; type: Display }) =>
  h(
    "section",
    { class: "term", "aria-label": "Expression at the cursor" },
    heading("Expression", lineColumn(term.range.start)),
    h(
      "div",
      { class: "goal-type" },
      h("span", { class: "turnstile", "aria-hidden": "true" }, ":"),
      renderDisplay(term.type),
    ),
  );

const severities = ["", "error", "warning", "information", "hint"];
const severityIcons: Record<string, IconName> = {
  error: "error",
  warning: "warning",
  information: "info",
  hint: "lightbulb",
};

export const renderMessages = (
  diagnostics: readonly Diagnostic[],
  messages: readonly { severity: number; text: string }[],
) => {
  if (diagnostics.length === 0 && messages.length === 0) return undefined;
  const row = (severity: string, text: string, where?: string) =>
    h(
      "div",
      { class: `message ${severity}` },
      icon(severityIcons[severity] ?? "info", "severity"),
      h("pre", {}, text),
      where && h("span", { class: "where" }, where),
    );
  return h(
    "section",
    { class: "messages", "aria-label": "Messages" },
    heading("Messages", String(diagnostics.length + messages.length)),
    ...diagnostics.map((diagnostic) =>
      row(
        severities[diagnostic.severity ?? 1] ?? "error",
        diagnostic.message,
        lineColumn(diagnostic.range.start),
      ),
    ),
    ...messages.map((message) => row(severities[message.severity] ?? "information", message.text)),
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
    { class: "goals", "aria-label": "Goals" },
    heading("Goals", String(goals.length)),
    goals.length ? list : h("p", { class: "empty" }, "No open goals in this file."),
  );
};

/** The number of open goals at each state of the timeline, drawn behind
    the scrubber: a proof's progress at a glance, with ticks at pinned
    states. A click shows that state. */
export const sparkline = (
  timeline: Timeline<Snapshot>,
  shown: number,
  view: (index: number) => void,
) => {
  const width = 100;
  const height = 20;
  const counts = Array.from(
    { length: timeline.length },
    (_, k) => timeline.at(k)!.state.goals?.goals.length ?? 0,
  );
  const top = Math.max(1, ...counts);
  const step = counts.length > 1 ? width / (counts.length - 1) : 0;
  const x = (k: number) => (counts.length > 1 ? k * step : width / 2).toFixed(2);
  const y = (count: number) => (height - 3 - (count / top) * (height - 6)).toFixed(2);
  const line = counts.map((count, k) => `${x(k)},${y(count)}`).join(" ");
  const chart = svg("svg", {
    class: "spark",
    viewBox: `0 0 ${width} ${height}`,
    preserveAspectRatio: "none",
    role: "img",
    "aria-label": `Open goals over time: ${counts.join(", ")}`,
  });
  if (counts.length > 1) {
    chart.append(
      svg("polygon", { class: "area", points: `0,${height} ${line} ${width},${height}` }),
      svg("polyline", { points: line, "vector-effect": "non-scaling-stroke" }),
    );
  }
  for (let k = 0; k < counts.length; k++) {
    if (!timeline.at(k)!.pinned) continue;
    chart.append(
      svg("line", {
        class: "pin",
        x1: x(k),
        x2: x(k),
        y1: 0,
        y2: height,
        "vector-effect": "non-scaling-stroke",
      }),
    );
  }
  chart.dataset.shown = String(shown);
  chart.addEventListener("click", (event) => {
    const box = chart.getBoundingClientRect();
    if (counts.length > 1)
      view(Math.round(((event.clientX - box.left) / box.width) * (counts.length - 1)));
  });
  return chart;
};
