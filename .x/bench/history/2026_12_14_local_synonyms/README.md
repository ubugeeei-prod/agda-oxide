# Local bindings in logrel-mltt

[Decision 1242](../../../decisions/1242_local_synonyms.md) · [Additions](additions.tsv) · [Checked paths](current.txt)

The [previous inventory](../2026_12_14_let_shadowing/current.txt) included
29 of 94 logrel-mltt files. Resolving overloaded synonyms adds 31 files
with 2,948 definitions. Keeping a variable visible in a typed let's
right-hand side adds four more with 355 definitions. That brings the
total to 64 of 94 and the 47 additional projects to 2,899 of 9,424
(30.76%). Agda 2.8.0 checked `Logrel-MLTT.agda` with both pinned
libraries registered and `--no-default-libraries --library=logrel-mltt`.

Run the paths in table order with `ag2o check --jobs 1 --diagnostics compact --include .x/fixtures/git/logrel_mltt --include .x/fixtures/git/standard_library/src --eval-mode MODE FILES...`.
Use three invocations of 23, eight and four files. All 3,303 definition
counts matched across reference, cached, native and projection modes.
The serial command shares its remaining step budget across inputs.
Submitting the first 31 together exhausted it at file 24 in all modes.
Each addition also passed in its own process at the default limits.

`Definition/LogicalRelation/Fundamental.agda` exhausted the default
100 million steps in isolation. With `--max-steps 300000000`, its
366 definitions passed in 37.49 seconds at 635,781,120 bytes peak RSS.
With the same raised budget, checking `Logrel-MLTT.agda` stopped at
a type comparison in `Definition/Typed/Consequences/Substitution.agda`
line 130. Neither raised-budget run adds files to the default count.

## Checking the result

Compare the [native cases](../../../../agda-oxide/semantics/elab/notations/synonym_terms_test.ml)
with Agda 2.8.0 using `--no-libraries --double-check`.
Across 46 exploratory cases, the earlier checker accepted eight.
The new checker and Agda agreed on 22 acceptances and 24 rejections.
These include a later use under a binder, shadowed arguments, two
owners with the same arity, unused bindings, incorrect field types,
partial applications and a use of irrelevant evidence.
Nine typed shadowing cases agreed on five acceptances and four
rejections, including a name out of scope and an unsolved goal.

## Matching control

Compare ag2o831 at c1e220fd and ag2o834 with both changes on
Apple M2 Max and OxCaml 5.4.0+ox. Use this prefix in `control.agda`.

```agda
{-# OPTIONS --safe --without-K #-}
module control where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Bool using (Bool; true)
record R : Set where
  constructor pack
  field a b c : Nat
data Wrap : Set where
  pack : Bool → R → Wrap
pattern build w x y z = pack w (pack x y z)
take : Wrap → Nat
take (pack w (pack x y z)) = y
```

Append the following for N from 0 through 399.

```agda
fN : Nat → Nat
fN x =
  let t : Wrap
      t = build true 0 x 2
  in take t
```

For `inferred.agda`, change the module name and remove the annotation.
Agda 2.8.0 double checked both. Run each sample with
`/usr/bin/time -lp ag2o check --jobs 1 --no-libraries --diagnostics compact FILE`.
Alternate the two builds on the control and run the inferred input
on the new build. Discard a warmup round. All control outputs matched
and both inputs checked 808 definitions on the new build.

| [Eight-run medians](samples.csv) | Wall s | User s | RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| Before, control | 0.01 | 0.01 | 19,873,792 | 131,041,826 |
| After, control | 0.01 | 0.01 | 19,922,944 | 130,647,320.5 |
| After, inferred | 0.01 | 0.01 | 19,505,152 | 129,346,117 |

The control used 48 KiB more peak RSS and 0.30% fewer instructions.
The inferred input exercises a different path and has no timed baseline.
