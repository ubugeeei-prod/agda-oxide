# Package coverage at 81e9a119

The [combined run](results.json) accepted 1,408 of 2,381 modules on
Darwin arm64 at `81e9a1198ff8b85da80433797a851cac6768904c`.
Each source starts a fresh development checker with its imports,
a 30-second timeout and a 65,536-byte limit per stream. The upstream
comparison and native coverage ran concurrently.

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 7 --output .tools/packages
```

| Package | Accepted | Gain since 10bdd8e9 | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: |
| Standard library v2.4 | 1,161 / 1,187 | [0](compare_standard_library.json) | 24 | 2 |
| Cubical v0.9 | 144 / 1,091 | [0](compare_cubical.json) | 947 | 0 |
| agda2hs v1.4 | 103 / 103 | [0](compare_agda2hs.json) | 0 | 0 |

All pinned outcomes match the [previous run](../2026_12_13_package_coverage_10bdd8e9/README.md).
Three standard library modules passed with warnings. In Cubical v0.9,
745 roots still stop at the [square endpoint](../../../decisions/0705_square_endpoint_oracle.md).
Both corpus commands report incomplete runs.

## System.Clock

System.Clock and its importer Test.Golden both hit the depth limit.
A diagnostic build distinguished depth from step exhaustion. Checking
through line 73 of System.Clock succeeds. Including `time` through
line 85 exhausts the budget. Replacing `1000000000` with `1` in a
copy of the complete module lets agx check all 18 definitions.

```agda
module OffsetType where
open import Agda.Builtin.Nat
record Time : Set where
  constructor mkTime
  field ns : Nat
diff : Time → Time → Time
diff (mkTime a) (mkTime b) = mkTime ((1000000000 + b) - a)

open import Agda.Builtin.Equality
use : ∀ a b → diff a b ≡ diff a b
use a b = refl
```

Agda 2.8.0 with `--safe --double-check` accepts both constants in this
reduction. All four agx modes exhaust the budget on the example above
and succeed with `1`. Defining `diff` alone succeeds even with the larger
constant. The corpus runs use the original files and resource limits.

## Source checks against Agda 2.8.0

Agda previously checked all [1,187 standard library files](../2026_12_12_package_coverage_9cc34da5/upstream.md)
and [103 agda2hs modules](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv).
Agda accepted the 144 successes in [cubical.json](cubical.json).
Use the [importer instructions](../2026_12_12_package_coverage_9cc34da5/upstream.md#cubical-v09)
with the module name Accepted53. The importer SHA-256 was
`7c17474ddc52bbcdfbc0d8afbab2bc7ca311c2438d18d65ae1dbc5ef3551ebb4`.
These comparisons establish source acceptance under the library flags.
Equivalence of elaborated terms remains open.

## Cubical after the upstream correction

Repeat the [separate checkout procedure](../2026_12_12_package_coverage_87aaf90e/README.md#cubical-after-the-upstream-correction)
on `f92da774dd687f717fd0db4e095768e1b73c7a8f` with eight workers. Both
runs used the same executable SHA-256. The isolated manifest and gitlink
change explains `working_tree: true` in [the report](upstream/results.json).

| Comparison on the same files | Previously accepted | Added | Lost |
| --- | ---: | ---: | ---: |
| [dd2d1c5d](upstream/compare_before.json) | 111 | 212 | 0 |
| [10bdd8e9](upstream/compare_after.json) | 320 | 3 | 0 |

Of [1,257 roots](upstream/cubical.json), 323 passed, 933 were rejected
and [Woset.Simulation](../../../decisions/0939_woset_projection.md) exhausted
the budget. Agda accepted all 323 imports. The Accepted53 importer SHA-256 was
`039c88b3ad59c54c6787f2a99bd45e200b6dc1a264183c55759d8c6de25adaf3`.

[Recovering fields of generalized parameters](../../../decisions/0947_generalized_fields.md)
unblocked three modules under Algebra.Group. Reference, native, cached
and projection modes produced identical output for Instances.Pi (25
definitions), MorphismProperties (156) and Subgroup (126) in a batch
with two workers. The [separate lambda probe](../2026_12_13_package_coverage_bc3dd2dc/README.md#the-next-record-macro)
using IsMonoidHom directly still disagrees with Agda.

### Qualified operator fields

527 roots first stop at Algebra.AbGroup.Base line 128, which defines
`AbGroupStr.- snd (Group→AbGroup G +Comm) = inv (snd G)`.
The following reduction needs only the builtin naturals.

```agda
module OpBare where
open import Agda.Builtin.Nat
record Op : Set where
  field -_ : Nat → Nat

sample : Op
Op.- sample = suc
```

Agda 2.8.0 accepts this under `--safe --double-check`. agx reports
that a clause cannot define a qualified name. Both accept the explicit
field name `Op.-_ sample = suc`. In a copy of the full module,
`AbGroupStr.-_ (snd (Group→AbGroup G +Comm)) = inv (snd G)` clears the
first diagnostic but agx then exhausts the checking budget. The 527
shared diagnostics do not predict how many modules a fix would unblock.

## Verification

[CI](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49011522406)
ran 4,679 named tests. Agda [double-checked](../../../decisions/0946_double_check_specifications.md)
the 138 safe specifications. The four agx evaluators agreed on the
same sources. The [instrumented run](coverage.json) covered 37,618 of
39,028 lines and 19,199 of 21,168 outcomes with no skipped points.
The [level tests](../../../decisions/0940_reciprocal_bound_tests.md)
detected 55 of 71 mutations. Separate repairs prevent treating a
[let variable as a defined name](../../../decisions/0943_let_quotation.md)
or [a lifted let as quoted syntax](../../../decisions/0945_quoted_let_values.md).
