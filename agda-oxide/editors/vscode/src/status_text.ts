// Short texts the editor shows: the status bar item's summary of the active
// document, and one-line summaries of command results.

export type StatusSummary = {
  server: "stopped" | "starting" | "running";
  checking: boolean;
  errors: number;
  warnings: number;
  goals: number;
};

const plural = (count: number, one: string) => `${count} ${one}${count === 1 ? "" : "s"}`;

/** The item's text and a one-line summary, without the `vscode` module.
    The text is short: a Codicon and the count that matters most. */
export function statusText(summary: StatusSummary): {
  text: string;
  tooltip: string;
  severity: "ok" | "warning" | "error";
} {
  if (summary.server === "stopped") {
    return {
      text: "$(debug-disconnect) Agda",
      tooltip: "The ag2o language server is not running",
      severity: "warning",
    };
  }
  if (summary.server === "starting") {
    return {
      text: "$(loading~spin) Agda",
      tooltip: "Starting the ag2o language server",
      severity: "ok",
    };
  }
  if (summary.checking)
    return { text: "$(loading~spin) Checking", tooltip: "Checking…", severity: "ok" };
  const goals = plural(summary.goals, "goal");
  if (summary.errors > 0) {
    const errors = plural(summary.errors, "error");
    return {
      text: `$(error) ${errors}${summary.goals > 0 ? `  $(target) ${summary.goals}` : ""}`,
      tooltip: `${errors}, ${goals}`,
      severity: "error",
    };
  }
  if (summary.goals > 0) {
    return { text: `$(target) ${goals}`, tooltip: `Checked; ${goals} open`, severity: "warning" };
  }
  return { text: "$(pass) Agda", tooltip: "Checked, no goals", severity: "ok" };
}

/** One line of at most `limit` characters standing for `text`. */
export function inlineSummary(text: string, limit = 120): string {
  const line = text.replace(/\s+/g, " ").trim();
  return line.length <= limit ? line : `${line.slice(0, limit - 1)}…`;
}
