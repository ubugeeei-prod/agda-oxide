# 2144. Resolve constructor notation in patterns

Agda Core's `Reduce` declares `syntax EnvCons e x v = e , x ↦ v`.
The pattern grammar admitted constructor operators and pattern
synonyms but dropped notation entries whose captured target was a
constructor. The comma also starts an ordinary pair pattern.

Keep a notation in the constructor grammar when its captured target
is a constructor. Use the existing clause-head check for explicit
pattern holes and restore argument order using the declaration's
plan. Keep trailing operands separate. Resolve and remember the
captured constructors as for a direct constructor operator.

Agda 2.8.0 with `--no-libraries --double-check` and the checker
agree on a reordered pattern with the pair operator in scope and
on a wildcard in the last hole. Both reject a reordered field of
the wrong type, a missing leaf case, a hidden argument in an
explicit hole and notation for an ordinary function in a pattern.
Binding and hidden notation plans remain unsupported in patterns.

[Fixture checks and equivalent control](../bench/history/2026_12_16_constructor_pattern_notation/README.md)
