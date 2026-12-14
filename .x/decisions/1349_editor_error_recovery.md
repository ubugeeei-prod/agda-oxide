# Error recovery for editor checks

## Decision

An editor check that fails continues past its error to report later errors
and to resolve later names. `Recovery.check` runs the ordinary check. When
it fails inside a top-level declaration of the checked source, it blanks that
declaration and the other declarations of the names it declares, and checks
the blanked source again, until a check succeeds or a budget runs out.

- Blanking replaces every byte of the failed declarations except line breaks
  by a space. Positions, lines, and layout of everything else are those of
  the original source, so the errors and names of a further check are
  positions in the original. When blanking would make a later
  `module M where` the header of a file without one, an empty `private` block
  holds its place.
- The result stays the first check's: the module checks only if the original
  does. The first error is reported exactly as before; later errors follow,
  all sorted by position.
- A later error that only says that a blanked name is not in scope means that
  the declaration depends on a failed one. It is blanked in turn without a
  diagnostic of its own. Such errors would only repeat the cause the editor
  already shows.
- Imports and openings are not blanked: an error there ends recovery, as do
  errors in other files, resource failures, and an error inside a blanked
  declaration.
- At most 16 errors are reported, and the further checks together take at
  most the editor's step budget.
- Only the editor path recovers: `Workspace.check`, the language server, and
  the playground worker. `ag2o check` and the batch and CLI paths run one
  check and stop at the first error, as before.

## How Agda behaves, and where this goes beyond it

Agda's type checker stops at the first type error of a module and reports
that one error. Its interactive mode still highlights the names the scope
checker resolved, since scope checking finishes before type checking starts,
and it keeps earlier highlighting.

Recovery reports more errors than Agda. Each further error comes from an
ordinary check of a source without the failed declarations, so it is an
error Agda would report for that source too. Nothing a further check accepts
is reported as accepted: the original source's result is its first error.
A failed declaration is never replaced by a postulate or any other stand-in
that later declarations could use. It is absent, so a use of it fails and is
skipped. A later error can still be one that fixing the first error removes,
for example when the failed declaration's absence changes instance search.

## Rationale

Re-checking a blanked source needs no change to the elaborator and no undo
of its state, which is shared and mutable across a check. Every further
check obeys the same rules and bounds as any check. Recovering inside the
elaborator could leave its metavariables, postponed constraints, and partly
declared definitions in states no ordinary check reaches.

Blanking whole top-level declarations is coarse. An error inside a `where`
block, a nested module, or a `mutual` block blanks the whole top-level
declaration containing it, and the names it declares become unavailable for
the rest of the file.

## Evidence

- `agda-oxide/semantics/check/recovery_test.ml`: an error-free source is
  checked once; later errors are reported after an early one, with the first
  error unchanged and names after it resolved; a use of a failed declaration
  is skipped while later errors are still found; errors in `where`, module,
  and `mutual` blocks; the error budget; an import error ends recovery.
- `agda-oxide/lsp/navigate_test.ml` publishes every error and answers hovers
  past them; `highlight_test.ml` classifies names after an error.
- `recovery.agda` proves that blanking keeps the length and the line breaks.
- On `unify.agda`, a check through recovery without errors retired
  574,462,837–578,086,374 instructions against 579,214,543–592,623,322 for
  the plain check, the same within run-to-run noise. With an error at line
  576 of 3,699, the plain check stopped after 172,567,025–174,680,223
  instructions and recovery checked the rest of the file for
  732,871,184–734,259,474 in all: about one more full check.

## Open questions

- Recovery inside a declaration, such as checking the other clauses of a
  function whose first clause fails, is not attempted.
- A dependent declaration is silent. A related-information link from the
  primary error to the declarations it disabled could explain them.
