# 2285. Serve Agda's interaction through an `ag2o/` LSP extension

Owner goal, 2026-12-16: editor integration at least as rich as Lean 4's
VS Code extension, in VS Code, Neovim, Emacs, Helix and Zed. Four lanes
share one wire protocol. This record covers the server side: goals,
the infoview, Agda's interaction commands, and the input table.

## Decision

- The protocol is [`agda-oxide/lsp/interaction_protocol.md`](../../agda-oxide/lsp/interaction_protocol.md).
  It is advertised under `capabilities.experimental.ag2o` with a version
  number, a command list, and one member per optional feature, so clients
  detect features instead of comparing versions.
- Goals are an editor view. `ag2o check`, `Workspace.check` and the
  diagnostics the server publishes keep treating `?` as the error
  `unsolved goal`, as they did before. The goal list comes from a separate
  editor-only check of the same version, in which each interaction point
  elaborates to a frozen metavariable of the expected type. A frozen
  metavariable is never solved and is not reported as unsolved, so the
  declaration around the goal is checked to its end and later goals are
  reached. The result of that check is never reported as success: it is
  used only to print goal types and contexts.
- The input table is one OxCaml source of truth in `agda-oxide/input/`,
  extracted from Agda 2.8.0's `agda-input.el` by an owned tool, and served
  both by `ag2o/abbreviations` and as data for editor setup.

## Rationale

Agda's interaction points are metavariables that stay open while type
checking continues; the goal buffer prints their types after the file
has been checked. Recording the goal at the point where the elaborator
meets `?`, and printing it only after the check finishes, shows the type
with every metavariable solved later in the declaration, as Agda does.

A separate check keeps the error-recovery path
([1349](1349_editor_error_recovery.md)) and every published diagnostic
unchanged, and it never lets an incomplete declaration become usable by
another check. The proof quick fix already runs such a second check
([1515](1515_lsp_proof_selections.md)).

## Open questions

- Agda can solve an interaction metavariable by unification; a frozen one
  makes such an equation wait and the declaration report an unsolved
  constraint. The goal list still shows the goal.
- The Emacs TeX input method that `agda-input.el` inherits is not part of
  Agda's sources; only the Agda-specific translations are included.
