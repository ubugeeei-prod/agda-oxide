# 2370. Determine path macro goals under binary transport and congruence

In `subst2 P p (solve R) z`, the proof is separated from the family by
another proof. Inspect at most two direct proof operands with a later
argument still available. Checking P first lets the result and z fix
the endpoints. The binary example failed before the change.

In `cong f (solve R)`, the path can appear in the type of the result.
Check the map before the proof and use the existing constrained operand
mechanism when the result depends on the proof. The comparison of the
images can then determine the source endpoints. A constrained term
still has to check against the domain and unify with its placeholder.
This also applies to both proofs of dependent binary congruence.
The evaluator, conversion rules and reflection interpreter are unchanged.

Agda 2.8.0 and all four Ag2O modes agreed on seven reduced inputs.
The three positive cases cover binary transport and unary and binary
dependent congruence. Altering either image argument in the binary case
fails at the respective proof. The unary and transport mutations also
fail. The binary congruence case passes at 10,066 steps per module and
reports Resource at 10,065. The scoped release run had 3,163 named
cases, including upstream acceptance and rejection.

[Root checks and process controls](../bench/history/2026_12_17_cubical_congruence/README.md)
record the measured impact. A remaining case is a macro under a written
lambda in Determinant.Base at 601:8.
