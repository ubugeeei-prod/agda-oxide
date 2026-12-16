# Compare functions blocked by a generalized variable

Graded Type Theory checks an argument built with `wfRecBuilder` against
a family indexed by `kit′`. A case split waits for a generalized level.
The builder still expects an argument, and the wrapper exposes the same
call only when applied. The checker postponed the equation even after
freezing the level.

In solving mode, try eta when one checked function is blocked on a
frozen metavariable and the other is a partial function. Preserve the
blocked call. Recover both residual types from their declared telescopes
and require ordinary function types with a relevant, non-erased argument.
Compare the complete types, including binder modes. Apply the functions
to the same fresh variable and compare their results under the binder.
The nested trial commits only when both comparisons finish without a
new pending equation. A failed trial leaves the existing inversion and
postponement rules in control. Exhaustion propagates and spent steps
remain charged.

The [Agda example](../../agda-oxide/semantics/core/unify/unify_conversion.agda)
proves a round trip between two indexed families. Its `consume` signature
exercises conversion while generalizing the index. The baseline leaves
that signature unsolved. Agda 2.8.0 double-checked it and all four
processor modes accepted it. All five checks rejected three variants
changing the function in the required family to return `builder n (suc x)`,
`builder (suc n) x` or `zero`. Agda reports unequal terms where Ag2O
leaves a constraint unsolved. This example does not prove implementation
refinement.

[Kernel tests](../../agda-oxide/semantics/core/unify/unify_narrowing_test.ml)
cover both orientations, an unfrozen blocker, a read-only comparison,
distinct indices, different binder modes, rollback of a domain solution
and a one-step-short budget. Operand capture and rewriting remain outside
the rule. Whether to support irrelevant functions here remains open.

[Package checks and measurements](../bench/history/2026_12_16_frozen_eta/README.md)
