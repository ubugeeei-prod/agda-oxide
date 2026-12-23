# Evaluate indexed observations on demand

TypeTopology's Cantor search observes a single position in a recursively
produced stream. Evaluating both operands first unfolds choices that a
successor branch discards. In a unary clause of the form
`scan (suc n) (observe n)` with a large machine natural, try the existing
delayed interpreter. The shape selects the attempt. The checked clauses
and demanded arguments determine the answer.

Tail calls and lambda applications need no pending return frame. Each
still spends fuel, and forcing delayed cells and projection receivers
still checks depth. Limit indexed attempts to half the remaining budget
and at most 2^24 steps. Preserve the smaller wide-number limit. Only a
concrete number or a fully applied nullary constructor can escape the
indexed attempt. Unsupported observations fall back with work charged.

The unit test runs 10,000 tail calls with a depth bound of 32 and checks
the step charge. In reference mode with one job and `OCAMLRUNPARAM=o=25`,
release A exhausted the budget at CantorSearch.lagda:316:22 (1.29 user
seconds, 107,249,664 bytes peak RSS). B completed 84 definitions (1.95
user seconds, 203,440,128 bytes). These runs cover different amounts of
work. All four modes rejected both false claims by type mismatch when
applying `refl` to `prc-example 10000 ＝ ₁` and `κ₁-example 100000 ＝ ₀`.
Do other large observations need a different entry shape?

See the [control measurements](../bench/history/2026_12_23_indexed_natural_demand/README.md).
