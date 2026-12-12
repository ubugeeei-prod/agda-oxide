# Package coverage at 3ba9b5af

The [combined run](results.json) accepted 1,394 of 2,381 modules on
Darwin arm64 at `3ba9b5afd6f3e3fb8b1abe83448431b133ada148`.
Each source starts a fresh development checker with its imports,
a 30-second timeout and a 65,536-byte limit per stream. The upstream
comparison and native test coverage ran concurrently.

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 8 --output .tools/packages
```

| Package | Accepted | Gain since 066084a8 | Rejected | Incomplete |
| --- | ---: | ---: | ---: | ---: |
| Standard library v2.4 | 1,147 / 1,187 | [+2](compare_standard_library.json) | 40 | 0 |
| Cubical v0.9 | 144 / 1,091 | [0](compare_cubical.json) | 947 | 0 |
| agda2hs v1.4 | 103 / 103 | [0](compare_agda2hs.json) | 0 | 0 |

The [previous run](../2026_12_13_package_coverage_066084a8/README.md)
accepted 1,145 standard library modules. [Reciprocal level bounds
under permuted binders](../../../decisions/0923_permuted_level_bounds.md)
let Data.Container.Indexed.Combinator and Data.Container.Indexed.FreeMonad
check 68 and 66 definitions. Both roots produced identical output
in all four evaluation modes. Three standard library modules passed
with warnings. No previous success was lost. In Cubical v0.9, 745
roots still stop at the [square endpoint](../../../decisions/0705_square_endpoint_oracle.md).

## Source checks against Agda 2.8.0

Agda previously checked all [1,187 standard library files](../2026_12_12_package_coverage_9cc34da5/upstream.md)
and [103 agda2hs modules](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv).
Agda accepted the 144 successes in [cubical.json](cubical.json).
Use the [importer instructions](../2026_12_12_package_coverage_9cc34da5/upstream.md#cubical-v09)
with the module name Accepted47. The importer SHA-256 was
`aa8af6d02b68bf0b9f9902fdffaab8990eb9523a3582e2e24538c758a3e4f9e9`. These comparisons check source
acceptance under the library flags. Equivalence of elaborated terms
remains open.

## Cubical after the upstream correction

Repeat the [separate checkout procedure](../2026_12_12_package_coverage_87aaf90e/README.md#cubical-after-the-upstream-correction)
on `f92da774dd687f717fd0db4e095768e1b73c7a8f` with six workers. Both
runs used the same executable SHA-256. The isolated manifest and gitlink
change explains `working_tree: true` in [the report](upstream/results.json).

| Comparison on the same files | Previously accepted | Added | Lost |
| --- | ---: | ---: | ---: |
| [dd2d1c5d](upstream/compare_before.json) | 111 | 131 | 0 |
| [066084a8](upstream/compare_after.json) | 231 | 11 | 0 |

Of [1,257 roots](upstream/cubical.json), 242 passed, 1,015 were rejected
and none were incomplete. Agda accepted all 242 imports. The Accepted47
importer SHA-256 was
`dfdc09d61fc2f62f293fb029f932c50f819c74d3ade0a1d74d8fc10b78c425cb`.
Checking all 11 additions together with two workers produced identical
output in reference, native, cached and projection modes.

### Generated declarations and projected fields

[Macro auxiliaries](../../../decisions/0922_macro_auxiliaries.md)
let Displayed.Auto check all 81 definitions. Macros must supply
bodies for their declarations. The [Agda specification](../../../decisions/0925_macro_generation.md)
classifies the allowed operations on one name in a run. It assumes
that the signature and body checks succeed.

HITs.SetQuotients.Properties now checks 312 definitions. The first
three obstacles were [scope across fields](../../../decisions/0924_named_field_modules.md),
[overloaded path constructors](../../../decisions/0927_overloaded_path_constructors.md)
and [hidden arguments](../../../decisions/0928_hidden_projection_arguments.md).
An intermediate sweep at 2c15957b reached 241 successes but hit the
evaluation depth limit on HITs.SetQuotients.EqClass and Data.FinSet.Quotients.
[Lazy nested projections](../../../decisions/0931_nested_path_fields.md)
let EqClass check 46 definitions within the original budget.
Data.FinSet.Quotients now reaches Displayed.Record.

### The next reflection operation

Of the remaining rejections, 642 first reach Displayed.Record at
line 227. The macro invoked there has an [inferred signature](../../../decisions/0930_inferred_macros.md).
Agda and all four agx evaluators accept this smaller alias. They reject
changing the expected result to 5 and replacing `doCopy` in the macro
block with `zero`.

```agda
{-# OPTIONS --safe #-}
module Alias where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat
open import Agda.Builtin.Unit
open import Agda.Builtin.List
doCopy : Term → Term → TC ⊤
doCopy x h = unify x h
macro
  copy = doCopy
answer : Nat
answer = copy 4
ok : answer ≡ 4
ok = refl
```

The original macro runs `R.quoteωTC fs` at line 186 and then inspects
the reflected fields. Extending operand capture alone still left a
withheld reflection. The checker reports the unsupported operation.
The following smaller example
reproduces both failures. Agda 2.8.0 with `--safe --double-check`
accepts it and rejects changing the expected answer to 5.

```agda
{-# OPTIONS --safe #-}
module Omega where
open import Agda.Primitive using (Setω)
open import Agda.Builtin.Reflection
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat
open import Agda.Builtin.Unit
open import Agda.Builtin.List
data Fields : Setω where
  fieldAt : Nat → Fields
readField : Term → Term → TC ⊤
readField (con _ (arg _ n ∷ [])) h = unify h n
readField _ _ = typeError []
macro
  read : Fields → Term → TC ⊤
  read fs h = bindTC (quoteωTC fs) λ t → readField t h
answer : Nat
answer = read (fieldAt 4)
ok : answer ≡ 4
ok = refl
```

In the experiment, importing Agda.Builtin.Bool and wrapping the whole
`bindTC` expression in `withNormalisation true` let the example check
and still rejected 5. The default operation must preserve the original
operand syntax. The experiment is excluded from the counts.

## Verification

[CI](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49005338418)
ran 4,642 named tests. All four agx evaluators checked the 138 safe
specifications with identical output. The [instrumented run](coverage.json)
covered 37,291 of 38,664 lines and 19,031 of 20,960 branch outcomes
in 114 implementations with zero skipped points. See the focused
[mutation tests](../../../decisions/0926_sibling_relevance.md)
for relevance across fields.
