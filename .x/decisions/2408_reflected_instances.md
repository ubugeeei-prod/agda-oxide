# Resolve earlier tactic instances before catchTC

In Tactic.Nat.Simpl.Lemmas the arithmetic tactic gives its result
to a hole, then tries reflexivity on a second hole under catchTC.
Computing the equation needs the comparison field of an ordering
instance introduced by the first unification. Waiting until after
the trial left that equation blocked.

Before an outer trial, make one nonfinal instance pass only when
every pending instance belongs to the current source and tactic token.
Search outside the trial so termination checking retains the evidence.
Keep the existing rollback and refusal to commit unresolved non-level
constraints. A mixed queue or enclosing trial still defers the search.

Agda 2.8.0 and Ag2O accept the [reduced example](../../agda-oxide/semantics/elab/reflection/tc_interpreter_test.ml)
at zero and reject it at one. Agda reports the unequal terms. Ag2O
reports the handler's error. The original input now reaches line 108,
where the tactic tries to inspect a withheld reflection. Coverage stays
unchanged. See the [control comparison](../bench/history/2026_12_17_tactic_instances/README.md).
