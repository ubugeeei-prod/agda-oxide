# Hidden and nested patterns in agda-unimath

[Decision 1274](../../../decisions/1274_hidden_copatterns.md) · [Additions](additions.txt) · [Differential cases](cases.tsv) · [Samples](samples.tsv)

The three original files in [agda-unimath](https://github.com/UniMath/agda-unimath/tree/6ccc9c784201eb7c07f0cdc4eb646d20c5d36817)
raise its count from 1,800 to **1,803 of 3,071** over the
[previous inventory](../2026_12_14_small_equality/current.txt).
In the table `N` means `elementary-number-theory` and `G` means `graph-theory`.
All paths end in `.lagda.md`.

| Module | Previous blocker | Definitions |
| --- | --- | ---: |
| N/unit-elements-standard-finite-types | 87:6 | 26 |
| G/fibers-morphisms-reflexive-graphs | 89:8 | 35 |
| N/unit-similarity-standard-finite-types | imports unit-elements | 15 |

Use `U=.x/fixtures/git/agda_unimath/src` and
`ag2o check --jobs 1 --diagnostics compact --eval-mode MODE --include "$U" FILE`.
All three files passed separately at the default budget. In reference,
cached, native and projection modes, checking the first two together and
the third separately gave the counts above without diagnostics. A single
invocation on all three in table order exhausted the shared budget on
the third in each mode. The single invocation is excluded as a success.

Agda 2.8.0 checked the graph file and then unit-similarity including
unit-elements on fresh byte-identical dependency copies. From the copy
root use `agda --no-libraries --without-K --exact-split --no-import-sorts --auto-inline --no-require-unique-meta-solutions -WnoWithoutKFlagPrimEraseEquality --no-postfix-projections --double-check -i src src/FILE`.

## Additional projects

The [2,989 distinct paths](current.txt) cover at least 31.72% of 9,424
files across 47 additional projects. The three new files are independent
of [the Cubical version](../2026_12_14_project_dependencies/README.md#cubical-categorical-logic).
The cumulative count for each dependency is 2,936 with v0.9, 2,939
with 2d159b4d and 2,987 with f92da774. The union counts each file once.

## Reduced examples

In the table replace each literal `\n` in the source column with a line
break and append a final newline. Compare
`agda --no-libraries --double-check -i . TARGET` and
`ag2o check --jobs 1 --diagnostics compact --eval-mode MODE TARGET`.
Four modules newly pass with reduction proofs. All twelve negatives
remain rejected. Every mode gave identical output and all acceptance
decisions matched Agda. The diagnostic column gives the checker error.

## Equal-output control

Build both variants with OxCaml 5.4.0+ox on Apple M2 Max with the same
dependencies from `a8ac5f59`. Vary only `definitions.ml`. Use `-O3 -opaque -zero-alloc-check all`
and the [allocation probe](../2026_12_14_distinct_heads/README.md#equal-output-measurements).
Start `control.agda` with these lines.

```agda
{-# OPTIONS --safe --without-K #-}
module control where
open import Agda.Builtin.Nat using (Nat)
record Pair : Set where
  constructor pair
  field first second : Nat
open Pair using (first; second)
```

Append the following three lines for each suffix `N` from 0 through 159.

```agda
tabN : {n : Nat} → Nat → Pair
first (tabN {n} x) = n
second (tabN {n} x) = x
```

Agda double checked the control. Warm up each binary once and run
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact` with
eight copies of `control.agda`. Repeat the order before, after, after,
before four times. Every process printed 484 definitions eight times
with identical output.

| Median of eight | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.14 | 0.14 |
| User seconds | 0.06 | 0.06 |
| Allocated bytes | 65,910,880 | 67,037,280 |
| Peak RSS bytes | 23,183,360 | 22,814,720 |
| Retired instructions | 1,108,609,341.5 | 1,112,254,652.5 |

Median elapsed time was unchanged. Inspecting result types for hidden
arguments increased allocation by 1.71% and instructions by 0.33% on this
control. Peak RSS fell by 368,640 bytes.

| Input | SHA-256 |
| --- | --- |
| Unit elements | `f3367fffefca2d7b3e3474eb5d2f6fa1a1b742fa728624fed75826708096a8c6` |
| Reflexive graph fibers | `c6bb61bce8650086e610448c152e1211c2d0495b05c81f912d0ffc224cf1a897` |
| Unit similarity | `abcbf5ead31148c885d204628f4a213eaa1de6b8053bc8e28bfe0fd806267cb5` |
| Control | `becadc2c6d249eefc0d90ab2b7b8d962fa7a8b00c9583c5ab1a6ba063c649d9a` |
| Paired baseline | `66ed41e9b8235ae3bf1c885e38d8ac29a5dde72624fec6b77bf7f3bedc5608e2` |
| Paired change | `c797bd23251770b71c04a0369a003096bc69e113f0163cdbd043c3688da6b290` |
| Differential baseline | `7452d882b07b54bb7a313cd6d8a69bb64c52324460bf9e3e3ad22c8204eb2aaa` |
| Differential candidate | `6822484c562aa3c964f72c4bd0185fc748bf4e8f9cf26bbed170f5a8094bb8cc` |
