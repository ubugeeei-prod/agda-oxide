# Congruence on rational numbers in Agda Prelude

## Additional projects

The [5,310 successes](current.txt) cover 56.35% of 9,424 paths.
All [5,309 previous paths](../2026_12_19_unimath_ring_sequences/current.txt) are retained.

Agda Prelude reaches **138 of 139**. [Typed field comparison](../../../decisions/2699_fields_after_singletons.md)
lets cong-ratio infer its final argument after comparing the denominator
witnesses at unit. Numeric.Rational.Properties still fails at 64:35.

[Eight fresh reference controls](controls.tsv) used one worker
on Numeric.Nat.Prime.FundamentalTheorem. A at `30927161b` and B
with the change both returned 26 definitions each time. Mean user
CPU time rose from 3.6675 s to 3.6925 s and peak RSS from
103,497,728 to 103,989,248 bytes during concurrent package checks.
Expression (161), unification (355), elaboration (151), instance
(149), metaprogram (130) and both differential tests passed.

[Fresh release checks](integration.tsv) used the manifest include
root, compact diagnostics, one worker and default limits. The four
modes agreed on [the checked output](checks.txt). Agda 2.8.0 accepted
the [same sources](sources.sha256) in a separate export with
`--double-check --no-libraries` and the same source root, with a
rewrite warning in Tactic.Nat.Auto.Lemmas.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,267 / 12,343** cumulative
successes (58.88%). The [previous counts](../2026_12_19_unimath_ring_sequences/README.md#pinned-inventory)
change only for the [new paths](additions.txt). This count spans multiple revisions.

## Coverage by project

The counts are cumulative lower bounds over each project's
[manifest](../../../fixtures/manifest.json) roots and source extensions.

| Fixture | Checked | Total | Coverage |
| --- | ---: | ---: | ---: |
| `abstract_binding_trees` | 26 | 101 | 25.74% |
| `agda_calf` | 48 | 73 | 65.75% |
| `agda_core` | 25 | 25 | 100% |
| `agda_frp_js` | 0 | 33 | 0.00% |
| `agda_prelude` | 138 | 139 | 99.28% |
| `agda_unimath` | 2486 | 3071 | 80.95% |
| `agdarsec` | 27 | 27 | 100% |
| `algebraic_graphs` | 12 | 12 | 100% |
| `aopa` | 10 | 64 | 15.62% |
| `books` | 1 | 1 | 100% |
| `cart_cube` | 4 | 63 | 6.35% |
| `categories` | 19 | 157 | 12.10% |
| `cedille` | 24 | 50 | 48.00% |
| `club` | 40 | 75 | 53.33% |
| `cs410_14` | 15 | 48 | 31.25% |
| `cs410_17` | 8 | 24 | 33.33% |
| `cubical_categorical_logic` | 67 | 404 | 16.58% |
| `cubical_mini` | 318 | 546 | 58.24% |
| `equality` | 68 | 203 | 33.50% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 312 | 472 | 66.10% |
| `hott_agda` | 21 | 341 | 6.16% |
| `hott_game` | 11 | 32 | 34.38% |
| `hott_intro` | 13 | 50 | 26.00% |
| `hott_intro_agda` | 19 | 101 | 18.81% |
| `hott_uf` | 6 | 9 | 66.67% |
| `ial` | 79 | 91 | 86.81% |
| `kitcat` | 91 | 360 | 25.28% |
| `learn_you_an_agda` | 2 | 2 | 100% |
| `licata_hott` | 10 | 306 | 3.27% |
| `logrel_mltt` | 89 | 94 | 94.68% |
| `mech_type_theories` | 227 | 227 | 100% |
| `miller` | 35 | 35 | 100% |
| `one_lab` | 0 | 763 | 0.00% |
| `plfa` | 26 | 26 | 100% |
| `ps_lenses` | 23 | 23 | 100% |
| `schmitty` | 19 | 48 | 39.58% |
| `scope` | 14 | 14 | 100% |
| `standard_library_classes` | 98 | 98 | 100% |
| `standard_library_meta` | 50 | 75 | 66.67% |
| `stlc_to_cps` | 1 | 1 | 100% |
| `system_f` | 0 | 9 | 0.00% |
| `system_f_omega` | 17 | 17 | 100% |
| `type_topology` | 799 | 1035 | 77.20% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,310** | **9,424** | **56.35%** |
