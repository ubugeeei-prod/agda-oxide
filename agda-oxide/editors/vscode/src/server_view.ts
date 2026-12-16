// How the extension adjusts what the server shows in the editor, free of
// the `vscode` module so the tests can run it: which code lenses and
// diagnostics repeat what the goal decorations already say, and which
// commands a hover's links may run.

/**
 * The server's per-declaration lenses that say a declaration checks or
 * holds goals. The goal decorations and lenses show goals where they are;
 * a lens above every declaration that checks is noise. Lenses that report
 * a failure stay.
 */
export function quietCodeLens(title: string | undefined): boolean {
  return title !== undefined && /^(✓ checks|◯ \d+ goals?)$/u.test(title);
}

/** Diagnostics that only say a goal is open, shown as hints. */
export function quietDiagnostic(message: string): boolean {
  return /^(visible )?unsolved goal$/u.test(message.trim());
}

/** The commands that links in a server hover may run. */
export const trustedCommands: readonly string[] = [
  "ag2o.goal.give",
  "ag2o.goal.refine",
  "ag2o.goal.caseSplit",
  "ag2o.goal.auto",
  "ag2o.goal.inferType",
  "ag2o.goal.normalize",
  "ag2o.goal.typeAndContext",
  "ag2o.input.pick",
  "ag2o.infoview.toggle",
  "ag2o.infoview.reveal",
];

export type StartFailure = {
  message: string;
  /** Buttons, in order; the first is the suggested action. */
  actions: ("Set path…" | "How to install" | "Run doctor" | "Show output" | "Retry")[];
};

/**
 * What to tell the reader when `ag2o lsp` does not start: a missing
 * executable needs a path or an installation; one that starts and fails
 * needs a diagnosis.
 */
export function startFailure(command: string, error: string): StartFailure {
  if (/\bENOENT\b|not found|no such file/i.test(error)) {
    return {
      message: `Agda Oxide needs the ag2o language server, but \`${command}\` was not found. Install ag2o or set its path.`,
      actions: ["Set path…", "How to install", "Retry"],
    };
  }
  return {
    message: `The ag2o language server (\`${command}\`) did not start: ${error}`,
    actions: ["Run doctor", "Show output", "Retry"],
  };
}

/** Other extensions that claim `.agda` files and Agda's C-c chords. */
export const conflictingExtensions: readonly string[] = ["banacorn.agda-mode"];
