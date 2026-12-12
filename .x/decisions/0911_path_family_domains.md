# Wait for the domain of a dependent path family

At line 146 of HITs.SetTruncation.Properties in Cubical f92da774 the
family argument precedes the path. In the [reduction](../bench/history/2026_12_13_package_coverage_0e7c76de/README.md#cubical-after-the-upstream-correction),
checking the family immediately inferred an ordinary function for p.
Then p i0 could no longer compute to a. The later argument r has
precisely the required path type.

Defer an unannotated unary lambda with an unresolved explicit domain
and a sort as codomain when its body applies the checked PathP builtin.
Respect local shadowing and keep the lexical environment in the existing
postponed lambda. Retry with the same predicate and force the remaining
obligations before finishing a declaration. A trial delaying every
type family broke the nested pair pattern in Foundations.Function at
line 84. Record families must remain available to subsequent splits.

Agda 2.8.0 with double checking and agx accept the implicit and explicit
domain examples. Both reject each wrong endpoint, a reversed path and
a constant proof of an arbitrary dependent path. The unmodified file
moves to a stuck projection equation at line 307.
[Control measurements](../bench/history/2026_12_13_path_family_domains/README.md).
