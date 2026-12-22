# Look for an open level before reading a record family

The local split in `VII` in TypeTopology's
`Ordinals/Exponentiation/Taboos.lagda` waits for the universe of a
dependent pair. Reading the last argument first enters a large proof
under a lambda. An earlier level argument already contains an open
metavariable. A trace of the ordinary read exhausted the remaining
budget inside that lambda.

In lossy mode inspect at most eight recent arguments of a known
record domain for explicit nonconstant levels. Use the normal readback
predicate with the session's kept variables excluded. A match suffices
to postpone this split. Otherwise keep the full domain check. Skip the
lookahead for paths, operand capture and rewriting. No result survives
the call.

All four evaluators find the level under 16 steps in the regression
with 32 nested lambdas. The tests also exercise a filtered variable,
assignment, retraction and unique inference. A reference probe at the
pinned split reached the next declaration. Its type obligations still
exhaust the budget, so the package count stays unchanged.

See the [control measurements](../bench/history/2026_12_22_record_level_lookahead/README.md).
