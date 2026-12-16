# 2282. Inspect solved macro goals before inline record translation

A local definition at [CommRing.Univalence line 43](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/Algebra/CommRing/Univalence.agda#L43)
calls `autoDUARel`. One solved goal applies a second solved goal to the
context. Its body has a named function at the head. A non-eta constructor
marked INLINE elsewhere makes the checker inspect this clause too.

Agda 2.8.0 instantiates the clause before
`Agda.TypeChecking.RecordPatterns.recordRHSToCopatterns` checks the head.
Extend the fixed-head inspection from decision 2175 across solved lambda
closures. A non-projection definition is fixed under substitution. Do not
unfold its body. Charge each visited node and follow at most 32 additional
solutions. Fall back to the existing refusal on variables, projections,
unresolved links, marked constructors and exhaustion of this lookahead.

The regression uses reflected checkType and two unifications to reproduce
the linked goals. A stuck natural function and an unmarked constructor
check in Agda and all four local modes. Both checkers reject an unsolved
operand and a record in place of a natural. Agda also accepts the marked
record at its own type. We still refuse that case because translation
of this solved constructor is missing. The remaining question is how to
expose those fields without unfolding ordinary calls.

All 3,065 core, elaboration and upstream fixture cases passed.
[Measurements and the budget limit](../bench/history/2026_12_16_macro_heads/README.md)
include the full original input.
