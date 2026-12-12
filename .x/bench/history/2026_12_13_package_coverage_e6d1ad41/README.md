# Package coverage at e6d1ad41

The [combined run](results.json) started a fresh development checker
for each of 2,381 roots, including imports. It used Darwin arm64 at
`e6d1ad41e0070727c861ba7a58f400b2fa25845e`, a 30-second timeout per
root and a 65,536-byte limit per stream. Other checks ran concurrently.

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 8 --output .tools/packages
```

| Package | Accepted | Gain since 81e9a119 | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: |
| Standard library v2.4 | 1,167 / 1,187 | [+6](compare_standard_library.json) | 20 | 0 |
| Cubical v0.9 | 144 / 1,091 | [0](compare_cubical.json) | 947 | 0 |
| agda2hs v1.4 | 103 / 103 | [0](compare_agda2hs.json) | 0 | 0 |

All 1,408 successes in the [previous run](../2026_12_13_package_coverage_81e9a119/README.md)
still pass. The total rose to 1,414. Three standard library files passed
with warnings. In Cubical v0.9, 745 roots first fail at the
[square endpoint](../../../decisions/0705_square_endpoint_oracle.md) and
173 encounter `--lossy-unification`.

## Six standard library modules

[Suspending literal prefixes](../../../decisions/0951_open_natural_addition.md)
lets System.Clock check a billion-unit offset without constructing a
billion successors. Test.Golden then reached the same instance search
as System.FilePath.Posix. [Comparing constant witnesses](../../../decisions/0954_constant_instance_witnesses.md)
preserves the prerequisites of the chosen instance. That change added
System.FilePath.Posix, System.Directory, System.Environment, System.Process
and Test.Golden. All four agx modes agreed on the six modules.

## Source checks against Agda 2.8.0

Agda previously accepted all [1,187 standard library modules](../2026_12_12_package_coverage_9cc34da5/upstream.md)
and [103 agda2hs modules](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv).
Use the same standard library flags for this importer of the six gains.

```agda
{-# OPTIONS --guardedness --sized-types --rewriting #-}
module SystemChecks where
import System.Clock
import System.FilePath.Posix
import System.Directory
import System.Environment
import System.Process
import Test.Golden
```

Agda accepted this importer (SHA-256
`d9569b7c998c1aca57aeeacffef089f2353dd4b137e2f73e28957fd707b718a9`).
It also accepted all 144 successes in [cubical.json](cubical.json)
using the [Cubical importer procedure](../2026_12_12_package_coverage_9cc34da5/upstream.md#cubical-v09)
with module name Accepted56 (SHA-256
`3b2f37835abbf19c75ff03b99487a3ecd48e2ff74dbe2dc96fa70e073485b2a8`). This compares source acceptance. Equivalence of
elaborated terms remains open.

## Separate upstream Cubical checks

The last [full run on f92da774](../2026_12_13_package_coverage_81e9a119/README.md#cubical-after-the-upstream-correction)
accepted 323 of 1,257 roots. At e6d1ad41 we reran the 323 successes
in a batch with `agx check --include <root> --jobs 4`. Select accepted
rows from [the earlier outcomes](../2026_12_13_package_coverage_81e9a119/upstream/cubical.json)
in file order and replace the fixture path prefix with the checkout
root. All 323 passed. This subset does not update the full-run total.

At 81e9a119, 527 rejections first reached Algebra.AbGroup.Base line 128.
[Qualified field operators](../../../decisions/0950_qualified_operator_fields.md)
now resolve there. Agda accepted the original module under the library
flags. With agx, the first 216 lines check 169 definitions when copied
to AbTest216.agda with a matching module name. The corresponding
220-line prefix and the original file both exhaust the checking budget.

### Cost of the next declaration

The 220-line prefix ends in `snd InducedAbGroupEquiv = makeIsGroupHom p+`.
Under concurrent verification, single runs of the 216-line prefix, the
220-line prefix and the original module took 1.61, 15.44 and 15.11 user
seconds respectively. Peak RSS was 185,925,632, 1,115,619,328 and
1,131,970,560 bytes. These samples locate the cost and do not measure
a speedup.

A diagnostic build with the qualified field change hit the step limit
during eta expansion for termination checking. Quoting the remaining
type forced a projected transport of the `isGroup` field of `IsAbGroup`.
Reading back the field line alone used 34,114,328 steps in one trace.
Avoiding that quotation for fixed datatype heads let the 220-line
prefix finish, but the complete module still exhausted the budget.
Reusing the shared quotation inside the evaluator in that trial raised
peak RSS for the full module from about 1.42 GB to 1.63 GB and did not
complete the check. Both trials were discarded. The cost also occurs
outside termination checking, during conversion and copattern planning.

## Verification

[CI](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49014778415)
ran 4,687 named cases. Agda double-checked the 138 safe specifications,
including the [rigid prefix model](../../../decisions/0952_rigid_natural_prefixes.md).
Reference, native, cached and projection modes produced identical output
for all 138 in agx. Native refinement remains open. The
[instrumented run](coverage.json) covered 37,690 of 39,100 lines and
19,250 of 21,229 outcomes in 114 implementations with no skipped points.
