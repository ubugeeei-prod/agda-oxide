# Fixed successor indices and a moving side

[Decision 1154](../../../decisions/1154_indexed_square.md) covers
`Cubical/HITs/James/Inductive/Base.agda` at f92da774. The previous
checker stopped at the first path constructor at 31:5. All four
evaluators now check all 13 definitions using, for example,
`ag2o check --jobs 1 --eval-mode reference --diagnostics compact --include ROOT ROOT/Cubical/HITs/James/Inductive/Base.agda`
with ROOT set to the checkout. Agda 2.8.0 accepted the original
with the package options and a copy with `{-# OPTIONS --double-check #-}`
added to that module.

All four evaluator modes and Agda 2.8.0 with
`--safe --double-check --no-libraries` accepted the copied path and
square and the equation for the generic moving side. They rejected
a changed index, either wrong path endpoint, either wrong outer edge,
and an attempt to freeze the moving edge. Three valid forms remain
unsupported in the new fragment. These are a varying tail `p i`
under successor, a unary constructor spelled `suc` without a builtin
registration, and a point containing two moving lines. All four modes
also checked the adjacent specification (158 definitions).

## Package replay

The [checked module list](checked.txt) contains **769 of 1,257 modules
(61.18%)**. This adds James.Inductive.Base to the
[previous 768](../2026_12_14_sn_properties/README.md).
We compared the Git blob hashes of all 1,257 Agda files under
Cubical with f92da774dd687f717fd0db4e095768e1b73c7a8f. All matched.

The combined build checked 67 original entry points and 22 files
containing only module headers and imports in separate invocations.
The count uses distinct upstream paths only. To check a single
entry, run
`ag2o check --jobs 1 --diagnostics compact --include ROOT ROOT/PATH`
with the checkout as ROOT and the line from the list as PATH.

Two dependent modules still fail. James.Inductive.Reduced uses
a path between two moving sides at 56:5. James.Inductive.PushoutFormula
needs further support for pattern matching at 52:17.

## Recheck at 4f7f0921

After integrating 09bbcfbd, all 89 entries passed again with the same
769 distinct paths. All 1,187 standard library modules produced the
same output and warnings as before. The four evaluators also agreed on
all 139 project specifications. Repeating the complete Cubical v0.9
run with five jobs reproduced the [previous outcomes](../2026_12_14_function_lines/cubical.json)
byte for byte, including 172 successes, 919 rejections at the same
corner and no incomplete checks.

## Mutation checks

Run `./x mutate agda-oxide/semantics/elab/datatypes.ml agda-oxide/semantics/elab/datatypes_test.ml`.
At 4f7f0921 the 71 cases detected 223 of 375 changes. Removing the
`Indices.line_side` check at 435:17 went unnoticed. A point applied to
a path field `p i` then counted as a point applied to an earlier line
constructor. The new control detects that change. A second control
checks that a reversed constructor line on the **right** is supported.

Agda 2.8.0 with `--safe --no-libraries --double-check` accepts both
examples. All four Ag2O modes accept the reversed line and report the
path field as unsupported. Extending the rule to handle a general path
field remains open. Update this expectation when that case is supported.

With 73 cases, 224 changes were detected and 148 survived. In each run
three timed out and none were excluded. The only difference in the
survivor lists was the removal of the mutation at 435:17.

## Equal-output comparison

Use Wide.agda with the module Control0 and its body repeated
for suffixes 0 through 127. This exercises the existing bare-field
index check shared with the new rule. It excludes the new forms that
the previous checker rejects. Agda accepted the workload with
`--safe --double-check --no-libraries`.

```agda
{-# OPTIONS --safe --cubical #-}
module Wide where
open import Agda.Builtin.Nat
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
module Control0 where
  data T : Nat → Set where
    a : (n : Nat) → T (n)
    b : (n : Nat) → T (n)
    line : (n : Nat) → a n ≡ b n
  copy : {n : Nat} → T n → T n
  copy (a n) = a n
  copy (b n) = b n
  copy (line n i) = line n i
```

On Apple Silicon with the pinned compiler, pass Wide.agda eight times
to each fresh process running
`/usr/bin/time -l ag2o check --safe --jobs 1 --eval-mode reference --diagnostics compact`.
Both builds checked 640 definitions for each operand and returned
identical summaries. After one warmup pair, alternate the order for
[eight measured pairs](pairs.csv) starting with test655.

| Build | Median wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| test654 | 0.15 | 0.12 | 29,270,016 | 958,273,635 |
| test655 | 0.14 | 0.11 | 28,770,304 | 957,898,462.5 |

Median retired instructions changed by less than 0.04%. The small
timing difference is within the observed run-to-run variation.
