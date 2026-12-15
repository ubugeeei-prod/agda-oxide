# Read the universe of a solved local carrier

The [truncation equivalence proof](https://github.com/UniMath/agda-unimath/blob/6ccc9c784201eb7c07f0cdc4eb646d20c5d36817/src/foundation/truncation-equivalences.lagda.md#L522-L540)
composes equivalences over a dependent sum. Tracing conversion at
`equiv-tot` showed unresolved universe arguments while the checker
expanded the proofs inside the equivalences. The reference checker
exhausted both the default budget and a 240 million step trial.
Forcing more captured values during graph comparison also exhausted
the default budget.

A local `X : Set (i ⊔ j)` carries the same universe information as a
defined type with that sort. Once an argument `x : X` determines a
hidden carrier, its declaration tells us the level of the carrier.
Waiting until result comparison can bury this information inside
`(i ⊔ j) ⊔ m`, leaving `m` unresolved. The
[regression](../../agda-oxide/semantics/elab/scope/session_test.ml)
checks both orders of the join and rejects a proof that the inferred
level equals just `i`.

Extend the [early sort comparison](2126_solution_universes.md) to
bare local variables in the carrier and level positions. Read their
types in the original obligation's telescope. A variable with an
application or projection has no such direct lookup. Leave it to
the ordinary checks. A failed or postponed unification trial rolls
back, and all original obligations still run.

Keep the existing trigger on a shared definition with a joined
level among the first eight reversed eliminations. Inspect at most
sixteen recent obligations and charge each inspection. Skip this
work for cumulativity, cubical checking, rewriting and operand capture.
Whether applied local families justify a separate inference rule
remains open.

[Original sources, differential checks and equivalent-output costs](../bench/history/2026_12_16_local_carrier_levels/README.md)
