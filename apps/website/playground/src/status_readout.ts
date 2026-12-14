import type { CheckState, Diagnostic } from "./checker";

const severityNames = ["error", "warning", "info", "hint"] as const;

export function severityName(severity: number) {
  return severityNames[severity - 1] ?? "error";
}

/** "Checked", or counts by severity such as "1 error, 2 warnings". */
export function summarize(diagnostics: readonly Diagnostic[]) {
  if (diagnostics.length === 0) return "Checked";
  const counts = new Map<string, number>();
  for (const { severity } of diagnostics) {
    const name = severityName(severity);
    counts.set(name, (counts.get(name) ?? 0) + 1);
  }
  return severityNames
    .filter((name) => counts.has(name))
    .map((name) => {
      const count = counts.get(name) ?? 0;
      const plural = count === 1 || name === "info" ? name : `${name}s`;
      return `${count} ${plural}`;
    })
    .join(", ");
}

function duration(milliseconds: number) {
  return milliseconds < 1000
    ? `${Math.max(1, Math.round(milliseconds))} ms`
    : `${(milliseconds / 1000).toFixed(2)} s`;
}

/**
 * Renders the checker state into the status line. The elapsed time runs from
 * the request for a revision to its reply, as observed by this page.
 */
export function createStatusReadout(
  readout: HTMLElement,
  status: HTMLElement,
  elapsed: HTMLElement,
) {
  let requested: number | undefined;
  return (state: CheckState) => {
    switch (state.kind) {
      case "checking":
        requested = performance.now();
        status.textContent = "Checking…";
        readout.dataset.state = "checking";
        return;
      case "checked": {
        const errors = state.diagnostics.some(({ severity }) => severity === 1);
        status.textContent = summarize(state.diagnostics);
        readout.dataset.state = errors ? "errors" : state.diagnostics.length ? "notes" : "checked";
        elapsed.textContent =
          requested === undefined ? "" : duration(performance.now() - requested);
        return;
      }
      case "failed":
        status.textContent = state.message;
        readout.dataset.state = "failed";
        elapsed.textContent = "";
    }
  };
}
