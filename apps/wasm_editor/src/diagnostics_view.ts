import type { CheckState, Diagnostic } from "./checker";
import { severityName } from "./status_readout";

export type DiagnosticsPanel = {
  panel: HTMLElement;
  list: HTMLUListElement;
  note: HTMLElement;
  count: HTMLElement;
};

type Source = { lineAt(line: number): string };

const capitalized = (word: string) => word.charAt(0).toUpperCase() + word.slice(1);

// The source line with the diagnostic's range marked on it, as the command
// line checker prints it. Ranges that continue onto later lines are marked to
// the end of their first line.
function excerpt(text: string, { start, end }: Diagnostic["range"]) {
  const code = document.createElement("code");
  code.className = "diagnostic-excerpt";
  const indent = /^\s*/.exec(text)?.[0].length ?? 0;
  const from = Math.max(start.character, indent);
  const to = end.line === start.line ? Math.max(end.character, from) : text.length;
  const mark = document.createElement("mark");
  mark.textContent = text.slice(from, to);
  code.append(text.slice(indent, from), mark, text.slice(to));
  return code;
}

function entry(
  file: string,
  diagnostic: Diagnostic,
  source: Source,
  jump: (d: Diagnostic) => void,
) {
  const { start } = diagnostic.range;
  const severity = severityName(diagnostic.severity);
  const span = (className: string, text: string) => {
    const element = document.createElement("span");
    element.className = className;
    element.textContent = text;
    return element;
  };
  const button = document.createElement("button");
  button.type = "button";
  button.className = "diagnostic";
  button.dataset.severity = severity;
  button.append(
    span("inspector-heading", capitalized(severity)),
    span("diagnostic-location", `${file}:${start.line + 1}:${start.character + 1}`),
    span("diagnostic-message", diagnostic.message),
    excerpt(source.lineAt(start.line), diagnostic.range),
  );
  button.addEventListener("click", () => jump(diagnostic));
  const item = document.createElement("li");
  item.append(button);
  return item;
}

/**
 * Lists the diagnostics of the current revision. While a newer revision is
 * being checked, the previous entries stay in place and are marked stale.
 */
export function renderDiagnostics(
  { panel, list, note, count }: DiagnosticsPanel,
  state: CheckState,
  source: Source,
  jump: (diagnostic: Diagnostic) => void,
) {
  panel.setAttribute("aria-busy", String(state.kind === "checking"));
  if (state.kind === "checking") return;
  const diagnostics = state.kind === "checked" ? state.diagnostics : [];
  const file = state.kind === "checked" ? state.file : "";
  list.replaceChildren(...diagnostics.map((diagnostic) => entry(file, diagnostic, source, jump)));
  list.hidden = diagnostics.length === 0;
  count.textContent = diagnostics.length === 0 ? "" : String(diagnostics.length);
  note.hidden = diagnostics.length !== 0;
  note.textContent =
    state.kind === "failed"
      ? "The checker did not report on this revision."
      : "No diagnostics for this revision.";
}
