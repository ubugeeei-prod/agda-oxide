// Short texts the editor shows: the status bar item's summary of the active
// document, and one-line summaries of command results.

export type StatusSummary = {
  server: "stopped" | "starting" | "running";
  checking: boolean;
  errors: number;
  warnings: number;
  goals: number;
};

/** The item's text and tooltip, without the `vscode` module. */
export function statusText(summary: StatusSummary): {
  text: string;
  tooltip: string;
  severity: "ok" | "warning" | "error";
} {
  if (summary.server === "stopped") {
    return {
      text: "$(circle-slash) Agda",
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
    return { text: "$(loading~spin) Agda", tooltip: "Checking…", severity: "ok" };
  const goals = summary.goals === 1 ? "1 goal" : `${summary.goals} goals`;
  if (summary.errors > 0) {
    const errors = summary.errors === 1 ? "1 error" : `${summary.errors} errors`;
    return {
      text: `$(error) ${summary.errors} $(circle-large-outline) ${summary.goals}`,
      tooltip: `${errors}, ${goals}`,
      severity: "error",
    };
  }
  if (summary.goals > 0) {
    return {
      text: `$(check) Agda $(circle-large-outline) ${summary.goals}`,
      tooltip: `Checked; ${goals} open`,
      severity: "warning",
    };
  }
  return { text: "$(check) Agda", tooltip: "Checked, no goals", severity: "ok" };
}

/** One line of at most `limit` characters standing for `text`. */
export function inlineSummary(text: string, limit = 120): string {
  const line = text.replace(/\s+/g, " ").trim();
  return line.length <= limit ? line : `${line.slice(0, limit - 1)}…`;
}
