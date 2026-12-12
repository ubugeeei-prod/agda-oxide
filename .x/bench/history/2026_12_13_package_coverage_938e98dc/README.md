# Package coverage at 938e98dc

The [combined run](results.json) accepted 1,390 of 2,381 modules on
Darwin arm64 at `938e98dcf6b0124cb6dc4fc4aae51f45662b1a05`.
Each source starts a fresh development checker with its imports,
a 30-second timeout and a 65,536-byte limit per stream. Other builds
ran concurrently.

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 8 --output .tools/packages
```

| Package | Accepted | Gain since 0e7c76de | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: |
| Standard library v2.4 | 1,143 / 1,187 | [0](compare_standard_library.json) | 44 | 0 |
| Cubical v0.9 | 144 / 1,091 | [0](compare_cubical.json) | 947 | 0 |
| agda2hs v1.4 | 103 / 103 | [0](compare_agda2hs.json) | 0 | 0 |

The [previous run](../2026_12_13_package_coverage_0e7c76de/README.md)
and this run agree on every pinned verdict. Three standard library
modules passed with warnings. Cubical v0.9 still has 745 first failures
at the [square endpoint](../../../decisions/0705_square_endpoint_oracle.md).

## Source checks against Agda 2.8.0

Agda previously checked all [1,187 standard library files](../2026_12_12_package_coverage_9cc34da5/upstream.md)
and [103 agda2hs modules](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv).
Agda accepted the 144 successes in [cubical.json](cubical.json).
Use the [importer instructions](../2026_12_12_package_coverage_9cc34da5/upstream.md#cubical-v09)
with the module name Accepted42. The importer SHA-256 was
`4c27eb9e82f45edc22be72c70299bba3129aa8a278fd1320da123c6f92f5389a`.
These checks establish source acceptance under the library flags.
Equivalence of elaborated terms remains open.

## Cubical after the upstream correction

Repeat the [separate checkout procedure](../2026_12_12_package_coverage_87aaf90e/README.md#cubical-after-the-upstream-correction)
on `f92da774dd687f717fd0db4e095768e1b73c7a8f` with six workers. Both
runs used the same executable SHA-256. The isolated manifest and gitlink
change explains `working_tree: true` in [the report](upstream/results.json).

| Comparison on the same files | Previously accepted | Added | Lost |
| --- | ---: | ---: | ---: |
| [dd2d1c5d](upstream/compare_before.json) | 111 | 99 | 0 |
| [0e7c76de](upstream/compare_after.json) | 203 | 7 | 0 |

Of [1,257 roots](upstream/cubical.json), 210 passed, 1,047 were rejected and
none were incomplete. Agda accepted all 210 imports. The Accepted42
importer SHA-256 was
`9982b740478aec4449c2edc1b378109933f4cd6f1b6e54fc58aee6a00c327086`.

[Path domain inference](../../../decisions/0911_path_family_domains.md)
and [eta pair reconstruction](../../../decisions/0912_wrapped_eta_pair.md)
let all four agx evaluators check the 74 definitions in the original
HITs.SetTruncation.Properties. The other additions were HITs.SetTruncation,
HITs.FiniteMultiset.Base, Data.Cardinal.Base, Data.List, Data.List.Properties
and Data.Queue.Untruncated2ListInvariant. Rechecking all seven together
with two workers gave identical definition counts in all four modes.

Of the 651 roots previously stopped at line 146, seven now pass.
At the intermediate revision `815ec7a6`, 568 checks ended in
`Kernel.Unsolved_metavariable`. This was a checker failure. The
[reflected sort fix](../../../decisions/0913_reflected_sorts.md)
removed these internal errors. The same 568 roots now stop at
Reflection.RecordEquiv line 271. Across the full set, 100 stop
at Relation.Binary.Properties line 75 with an unsolved argument.

### Generated projections with arguments

Agda 2.8.0 accepts this reduction with `--double-check`. Changing
the body to `lit (nat 1)` makes the equality fail. agx rejects
both generated forms at the projection pattern and accepts the
equivalent written clause `Box.get box x = x`.

```agda
module Project where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.List
open import Agda.Builtin.Sigma
record Box : Set where
  field get : Nat → Nat
vArg : {A : Set} → A → Arg A
vArg = arg (arg-info visible (modality relevant quantity-ω))
box : Box
unquoteDef box = defineFun box
  (clause (("x" , vArg (def (quote Nat) [])) ∷ [])
    (vArg (proj (quote Box.get)) ∷ vArg (var 0) ∷ [])
    (var 0 []) ∷ [])
ok : Box.get box 2 ≡ 2
ok = refl
```

## Verification

[CI](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/48998483900)
ran 4,603 named tests. All four agx evaluators checked the 138
safe specifications with identical output. The [instrumented run](coverage.json)
covered 37,035 of 38,393 lines and 18,868 of 20,778 branch outcomes
in 114 implementations with zero skipped points. See the paired controls
for [path families](../2026_12_13_path_family_domains/README.md),
[wrapped pairs](../2026_12_13_wrapped_eta_pair/README.md) and
[reflected sorts](../2026_12_13_reflected_sorts/README.md).
