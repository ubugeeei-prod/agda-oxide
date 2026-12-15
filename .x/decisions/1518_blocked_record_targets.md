# 1518. Compare a blocked record target before its fields

PLFA `BigStep` passes a pair whose first field is a substitution with
a hidden type argument. The pair's expected type computes to a Σ type
after its closure metavariable is solved. Checking the substitution
against an open Σ carrier first specializes its hidden argument.

For a unique record constructor applied to all its explicit fields,
try comparing its result first when the expected type is blocked on a
metavariable. An unindexed record's result depends on its parameters.
Walk the field telescope with fresh variables to recover that result
and use the existing conversion trial. The ordinary application check
still checks the written fields and the final type.

Agda 2.8.0's application trace for the reduced test compares the Σ
result with `Choice ?b` before checking the substitution. The
[controls](../../agda-oxide/semantics/elab/expressions/heads_test.ml) keep the known
target accepted and reject an incorrect fixed specialization and a
hidden argument whose type gives the solver no way to infer its value.
[Package replay and timings](../bench/history/2026_12_15_blocked_record_targets/README.md)
record the restored module.
