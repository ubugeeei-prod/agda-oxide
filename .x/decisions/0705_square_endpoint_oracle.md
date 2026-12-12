# Keep checking the first corner of a flipped square

The two-library rerun through 8a14ffff uses the development profile
and eight workers per library. The raw outcomes are linked from the
[roadmap](../../agda-oxide/roadmap.md#where-the-standard-library-fixture-stands).
These are source checks. A rejection count alone does not establish
which implementation is right.

Pinned Agda 2.8.0 accepts Cubical.Foundations.Equiv.Properties with
the library flags. The call at line 195 supplies the first corner
of flipSquareEquiv as f x. Its first edge is cong f (η x), which
starts at f (s .fst (f x)). The written corner and the inferred
edge need not agree.

To isolate the oracle, check a renamed copy under the library flags
with --double-check in the module's OPTIONS pragma only. A global
--double-check instead fails in Prelude before reaching this example.
The local check rejects the inferred family for Σ-cong-equiv-snd
with UnequalTerms, reporting that a .fst (f x) differs from x.
A second local copy changing only the corner to f (s .fst (f x))
passes that check. agx still encounters a separate dependent pair
constraint in the modified example.

Keep the fixture intact and preserve endpoint checking.

## Upstream correction and remaining inference failures

Cubical [merged the corner correction](https://github.com/agda/cubical/pull/1339)
on 2026-12-04. The related [Agda conversion change](https://github.com/agda/agda/pull/8969)
concerns endpoint checks after anti-unification. Keep the v0.9 baseline
for comparisons. At [8daf687e](../bench/history/2026_12_12_package_coverage_8daf687e/cubical.json)
729 checks first stop at the original corner. This count gives no
estimate of how many complete checks would pass after a pin change.

For an independent control, export Cubical at
[`f92da774`](https://github.com/agda/cubical/tree/f92da774dd687f717fd0db4e095768e1b73c7a8f)
outside the fixture. From the export root, run

```sh
agda --no-libraries --safe --cubical --no-import-sorts -WnoUnsupportedIndexedMatch --guardedness -i . Cubical/Foundations/Equiv/Properties.agda
agx check --diagnostics compact --include . Cubical/Foundations/Equiv/Properties.agda
```

Agda 2.8.0 accepts the module and a renamed copy with a module-local
`--double-check`. The agx development build at `6cba3ba8` reports a
dependent pair mismatch at 189:33 in the first isomorphism of
`characterization`. Its inferred second component still contains a
metavariable where the expected family is `rCoh1`.

In another copy, rename the module to ExplicitCorner and supply
`{A = isHAEquiv f} {B = Σ _ rCoh1}` to `isoToEquiv` on line 189.
Agda accepts this copy. The first agx diagnostic moves to an unsolved
implicit argument of `equivΠCod` at 196:36. Use these two inputs to
distinguish the remaining inference problems. Neither contributes to
the pinned coverage counts.
