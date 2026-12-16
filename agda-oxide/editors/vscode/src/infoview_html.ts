// The infoview's content as HTML: the goal at the cursor with its context,
// the term's type, diagnostics and messages at the cursor, the last command
// result, pinned goals, every goal of the document and the proof-state
// history. Pure: the panel supplies the state and sends the HTML to the
// webview, which only attaches behaviour to the `data-action` attributes.

import type { Display, Goal, Range, Severity, WireDiagnostic } from "./protocol";
import { diffMarks, escape, Refs, renderDisplay } from "./render";

export type Result = { title: string; display: Display; error?: boolean };

export type Pin = { key: string; uri: string; label: string; goal: Goal; stale: boolean };

export type HistoryEntry = { label: string; goal: Goal };

export type InfoviewState = {
  /** The document's file name, for headings. */
  file?: string;
  /** Whether the server implements the ag2o infoview extensions. */
  connected: boolean;
  status: "starting" | "checking" | "ready" | "stopped";
  goal?: Goal;
  /** The same goal before the last edit, for highlighting what changed. */
  previous?: Goal;
  term?: { range: Range; type: Display };
  diagnostics: readonly WireDiagnostic[];
  messages: readonly { severity: Severity; text: string }[];
  result?: Result;
  goals: readonly Goal[];
  pins: readonly Pin[];
  history: readonly HistoryEntry[];
  /** Server commands the goal buttons may offer. */
  actions: ReadonlySet<string>;
};

export type Rendered = { html: string; refs: Refs };

const severityNames: Record<number, string> = {
  1: "error",
  2: "warning",
  3: "information",
  4: "hint",
};

function severityName(severity: Severity | undefined): string {
  return severityNames[severity ?? 1] ?? "error";
}

function goalLabel(goal: Goal): string {
  return `?${goal.id}`;
}

function position(range: Range): string {
  return `${range.start.line + 1}:${range.start.character + 1}`;
}

function button(action: string, label: string, title: string, data = ""): string {
  return `<button type="button" class="action" data-action="${escape(action)}"${data} title="${escape(title)}" aria-label="${escape(title)}">${escape(label)}</button>`;
}

function goalActions(
  goal: Goal,
  actions: ReadonlySet<string>,
  refs: Refs,
  pinKey?: string,
): string {
  const id = ` data-goal="${escape(goal.id)}"`;
  let html = "";
  if (pinKey === undefined) {
    if (actions.has("ag2o.give"))
      html += button("give", "Give", `Give the contents of ${goalLabel(goal)}`, id);
    if (actions.has("ag2o.refine"))
      html += button("refine", "Refine", `Refine ${goalLabel(goal)}`, id);
    if (actions.has("ag2o.caseSplit"))
      html += button("split", "Split", `Case split in ${goalLabel(goal)}`, id);
    if (actions.has("ag2o.auto") || actions.has("ag2o.solveOne")) {
      html += button("auto", "Auto", `Search for a solution of ${goalLabel(goal)}`, id);
    }
    html += button("pin", "Pin", `Pin ${goalLabel(goal)}`, id);
  } else {
    html += button("unpin", "Unpin", `Unpin ${goalLabel(goal)}`, ` data-pin="${escape(pinKey)}"`);
  }
  html += button(
    "copy",
    "Copy",
    `Copy ${goalLabel(goal)}`,
    ` data-text="${refs.text(goalText(goal))}"`,
  );
  return `<div class="actions">${html}</div>`;
}

/** The goal as Agda's Emacs mode prints it, for the clipboard. */
export function goalText(goal: Goal): string {
  const lines = [
    `Goal: ${goal.type.text}`,
    "————————————————————————————————————————————————————————————",
  ];
  for (const entry of goal.context) {
    const value = entry.value === undefined ? "" : ` = ${entry.value.text}`;
    lines.push(`${entry.name} : ${entry.type.text}${value}`);
  }
  for (const constraint of goal.constraints ?? []) lines.push(constraint.text);
  return lines.join("\n");
}

function renderContext(
  goal: Goal,
  refs: Refs,
  interactive: boolean,
  actions: ReadonlySet<string>,
): string {
  const visible = goal.context.filter((entry) => !entry.hidden);
  const hidden = goal.context.length - visible.length;
  if (goal.context.length === 0) return "";
  const split = interactive && actions.has("ag2o.caseSplit");
  const items = goal.context
    .map((entry) => {
      const value =
        entry.value === undefined
          ? ""
          : ` <span class="punct">=</span> <span class="value">${renderDisplay(entry.value, refs)}</span>`;
      const splitButton =
        split && entry.kind === "local"
          ? button(
              "split-var",
              "Split",
              `Case split on ${entry.name}`,
              ` data-goal="${escape(goal.id)}" data-name="${escape(entry.name)}"`,
            )
          : "";
      const classes = `hyp hyp-${escape(entry.kind)}${entry.hidden ? " hyp-hidden" : ""}`;
      return `<li class="${classes}" data-search="${escape(`${entry.name} ${entry.type.text}`)}"><span class="hyp-name">${escape(entry.name)}</span> <span class="punct">:</span> <span class="hyp-type">${renderDisplay(entry.type, refs)}</span>${value}${splitButton}</li>`;
    })
    .join("");
  const hiddenNote = hidden === 0 ? "" : ` <span class="muted">(${hidden} hidden)</span>`;
  return `<details class="context" open><summary>Context <span class="count">${visible.length}</span>${hiddenNote}</summary><ul class="hyps">${items}</ul></details>`;
}

function renderList(
  title: string,
  className: string,
  items: readonly Display[],
  refs: Refs,
): string {
  if (items.length === 0) return "";
  const lis = items.map((item) => `<li>${renderDisplay(item, refs)}</li>`).join("");
  return `<details class="${className}" open><summary>${escape(title)} <span class="count">${items.length}</span></summary><ul class="code-list">${lis}</ul></details>`;
}

export function renderGoal(
  goal: Goal,
  refs: Refs,
  options: { previous?: Goal; actions: ReadonlySet<string>; pinKey?: string; heading?: string },
): string {
  const interactive = options.pinKey === undefined;
  const previous = options.previous;
  const marks = previous === undefined ? [] : diffMarks(previous.type.text, goal.type.text);
  const changed =
    marks.length > 0
      ? ` <span class="badge" title="The goal changed since the last edit">changed</span>`
      : "";
  const heading = options.heading ?? `Goal ${goalLabel(goal)}`;
  const contents =
    goal.contents === undefined || goal.contents === ""
      ? ""
      : `<div class="contents"><span class="muted">Contents</span> <code>${escape(goal.contents)}</code></div>`;
  return (
    `<section class="goal" data-goal="${escape(goal.id)}" aria-label="${escape(heading)}">` +
    `<header><h3><button type="button" class="link" data-action="reveal" data-goal="${escape(goal.id)}" title="Show in editor">${escape(heading)}</button> <span class="muted">${position(goal.range)}</span>${changed}</h3>${goalActions(goal, options.actions, refs, options.pinKey)}</header>` +
    renderContext(goal, refs, interactive, options.actions) +
    `<div class="turnstile" aria-label="Goal type"><span class="punct">⊢</span> <span class="goal-type">${renderDisplay(goal.type, refs, marks)}</span></div>` +
    contents +
    renderList("Constraints", "constraints", goal.constraints ?? [], refs) +
    renderList("Boundary", "boundary", goal.boundary ?? [], refs) +
    `</section>`
  );
}

function renderDiagnostics(diagnostics: readonly WireDiagnostic[]): string {
  if (diagnostics.length === 0) return "";
  const items = diagnostics
    .map((diagnostic) => {
      const severity = severityName(diagnostic.severity);
      return `<li class="diagnostic ${severity}"><button type="button" class="link" data-action="reveal-range" data-line="${diagnostic.range.start.line}" data-character="${diagnostic.range.start.character}">${position(diagnostic.range)}</button> <span class="severity">${severity}</span><pre>${escape(diagnostic.message)}</pre></li>`;
    })
    .join("");
  return `<section class="diagnostics" aria-label="Messages at the cursor"><h2>Messages</h2><ul>${items}</ul></section>`;
}

function renderGoalList(state: InfoviewState): string {
  if (state.goals.length === 0) return "";
  const current = state.goal?.id;
  const items = state.goals
    .map((goal) => {
      const selected = goal.id === current ? ` aria-current="true" class="current"` : "";
      return `<li${selected}><button type="button" class="link" data-action="reveal" data-goal="${escape(goal.id)}">${escape(goalLabel(goal))}</button> <span class="muted">${position(goal.range)}</span> <code class="summary">${escape(goal.type.text)}</code></li>`;
    })
    .join("");
  return `<details class="all-goals" open><summary>All goals <span class="count">${state.goals.length}</span></summary><ul>${items}</ul></details>`;
}

function renderHistory(state: InfoviewState): string {
  if (state.history.length === 0) return "";
  const items = state.history
    .map(
      (entry, index) =>
        `<li><button type="button" class="link" data-action="history" data-index="${index}">${escape(entry.label)}</button> <code class="summary">${escape(entry.goal.type.text)}</code></li>`,
    )
    .join("");
  return `<details class="history"><summary>Proof history <span class="count">${state.history.length}</span></summary><ol>${items}</ol></details>`;
}

function statusLine(state: InfoviewState): string {
  const file = state.file === undefined ? "" : `<span class="file">${escape(state.file)}</span>`;
  const status = `<span class="status status-${state.status}" role="status">${escape(state.status)}</span>`;
  const degraded = state.connected
    ? ""
    : `<p class="notice">The server does not implement the ag2o infoview extensions; showing diagnostics and goal positions only.</p>`;
  return `<div class="topline">${file}${status}</div>${degraded}`;
}

/** The whole infoview body. */
export function renderInfoview(state: InfoviewState): Rendered {
  const refs = new Refs();
  let html = statusLine(state);
  if (state.result !== undefined) {
    const kind = state.result.error ? " error" : "";
    html += `<section class="result${kind}" aria-label="${escape(state.result.title)}"><header><h2>${escape(state.result.title)}</h2>${button("copy", "Copy", "Copy the result", ` data-text="${refs.text(state.result.display.text)}"`)}${button("dismiss", "×", "Dismiss the result")}</header><pre class="code">${renderDisplay(state.result.display, refs)}</pre></section>`;
  }
  if (state.goal !== undefined) {
    html += renderGoal(state.goal, refs, { previous: state.previous, actions: state.actions });
  } else if (state.connected) {
    html += `<p class="muted empty">No goal at the cursor.</p>`;
  }
  if (state.term !== undefined) {
    html += `<section class="term" aria-label="Type of the term at the cursor"><h2>Term</h2><div class="turnstile"><span class="punct">:</span> ${renderDisplay(state.term.type, refs)}</div></section>`;
  }
  html += renderDiagnostics(state.diagnostics);
  if (state.messages.length > 0) {
    html += `<section class="messages"><ul>${state.messages
      .map(
        (message) =>
          `<li class="${severityName(message.severity)}"><pre>${escape(message.text)}</pre></li>`,
      )
      .join("")}</ul></section>`;
  }
  for (const pin of state.pins) {
    const stale = pin.stale ? " (outdated)" : "";
    html += `<div class="pinned">${renderGoal(pin.goal, refs, {
      actions: state.actions,
      pinKey: pin.key,
      heading: `Pinned ${goalLabel(pin.goal)} · ${pin.label}${stale}`,
    })}</div>`;
  }
  html += renderGoalList(state);
  html += renderHistory(state);
  return { html, refs };
}

/**
 * The webview document: a strict policy that admits only the extension's
 * own stylesheet and the script carrying `nonce`, no remote resources.
 */
export function infoviewPage(options: {
  nonce: string;
  cspSource: string;
  styleUri: string;
  scriptUri: string;
}): string {
  const { nonce, cspSource } = options;
  const policy = [
    "default-src 'none'",
    `style-src ${cspSource}`,
    `script-src 'nonce-${nonce}'`,
    `font-src ${cspSource}`,
    "img-src data:",
  ].join("; ");
  return `<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta http-equiv="Content-Security-Policy" content="${escape(policy)}">
<meta name="viewport" content="width=device-width, initial-scale=1">
<link rel="stylesheet" href="${escape(options.styleUri)}">
<title>Agda Infoview</title>
</head>
<body>
<div class="toolbar" role="toolbar" aria-label="Infoview">
<input id="search" type="search" placeholder="Filter context (/)" aria-label="Filter the context">
<button type="button" class="action" data-action="refresh" title="Ask the server again" aria-label="Refresh">⟳</button>
<button type="button" class="action" data-action="pause" aria-pressed="false" title="Stop following the cursor" aria-label="Stop following the cursor">⏸</button>
</div>
<main id="root" aria-live="polite"></main>
<div id="tooltip" role="tooltip" hidden></div>
<script nonce="${escape(nonce)}" src="${escape(options.scriptUri)}"></script>
</body>
</html>`;
}
