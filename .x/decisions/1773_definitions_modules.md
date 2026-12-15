# Separate clause compilation and definition checking

Keep clause compilation and termination groups in Definition_clauses.
Definition_body handles the signature, postponed checks and registration.
Keep lookup and sealing in Definitions with the clause group that uses
them. The original inferred interface still accepts the split library.

A singleton clause cannot follow an earlier specializing split. Skip
building the helper search for that case. Avoid collecting ranges when
there are no deferred ranges and avoid scanning a singleton row already
marked used. Check catch-all warnings in their original depth-first order.

The first clause has an established root when grouping starts. Reuse it
and only look up roots for subsequent clauses. The tests preserve all 40
case bodies and their progress trace, including consecutive inferred let
bindings and signed functions. The [comparison](../bench/history/2026_12_15_definitions_modules/README.md)
records each allocation change.

Keep the three safe specifications installed and re-export their original
names. All passed upstream double checking and the four ag2o modes.
