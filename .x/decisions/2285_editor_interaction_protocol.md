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

## Commands as changed checks

Agda's commands elaborate an expression in the goal's context. The
elaborator reads names through the token stream of the checked file, so an
expression typed in the editor cannot be elaborated in a context recorded
from another check. Every command therefore checks the document with the
goal replaced: `give` the expression itself, `inferType` and `normalize`
`(let ag2o-term = (e) in ?)`, where a probe reports the type and normal
form the checker gives the parenthesized `(e)`, `refine` `e ? …`, and the
case split the rewritten clause. A change is accepted when neither the
inserted text nor the rest of its declaration has a new error. Each
command costs one editor check (refine up to eleven, case split one per
rejected clause); the result is always the checker's, never a guess.

## Evidence

- Pinned Agda 2.8.0 (`--interaction-json`) on the same sources:
  `Cmd_make_case` gave `f zero = ?` / `f (suc n) = ?`, `g []` /
  `g (x ∷ xs)`, `h x x₁ = ?` with nothing to split, and `k ()` for
  `Fin zero`; `Cmd_refine_or_intro` on `Nat → Nat → Nat` gave
  `λ x x₁ → ?`; `Cmd_infer` and `Cmd_goal_type_context` matched the
  server's replies. The command tests assert these outputs.
- `goals_test.ml`, `forms_test.ml`, `interaction_test.ml`,
  `commands_test.ml`, `case_split_test.ml`, `references_test.ml` and
  `hints_test.ml`, and the stdio replay in `agx_protocol_test.ml`.
- `ag2o check` and the published diagnostics still report each `?` as
  `unsolved goal` (`goals_test.ml` checks the ordinary check).

## Open questions

- Agda omits a case whose new field has an empty type (`m (fs x)` for
  `Fin (suc zero)`); the server keeps it because the checker accepts it.
- `mode` is accepted but every value prints the checker's normal form.

- Agda can solve an interaction metavariable by unification; a frozen one
  makes such an equation wait and the declaration report an unsolved
  constraint. The goal list still shows the goal.
- The Emacs TeX input method that `agda-input.el` inherits is not part of
  Agda's sources; only the Agda-specific translations are included.
