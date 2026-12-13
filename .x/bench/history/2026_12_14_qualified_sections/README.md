# Qualified sections with joined delimiters

Compare the 3681dc1c baseline with [decision 1188](../../../decisions/1188_qualified_sections.md)
on macOS arm64 and OxCaml 5.4.0+ox, building
`dune build -j 2 agda-oxide/bin/agx.exe`.

## Project coverage

The [combined inventory](checked.txt) adds
`Cubical/Categories/Displayed/Weaken.agda` to the
[previous 774 paths](../2026_12_14_ordinal_base/checked.txt), reaching
775 of 1,257 files (61.65%). The integrated CLI with SHA-256
`579689bf90896f025c825a8d9fad81e5465c7e425c7e8ac9a71bf86c23914bc2`
also checked the original in all four modes.

## Compatibility

Use Cubical f92da774. Run
`ag2o check --jobs 1 --eval-mode MODE --diagnostics compact --include ROOT ROOT/Cubical/Categories/Displayed/Weaken.agda`.
The reference baseline failed at 39:42. The candidate checked 28
definitions in reference, cached, native and projection modes under
the default resource limits. Agda 2.8.0 accepted the original module
with the package flags. An additional run with `--double-check`
failed in its dependency `Foundations/Prelude.agda` at 588:39
with `ShouldBePath`.

Agda 2.8.0 with `--double-check --no-libraries` and all four
evaluators agreed on four positive and five negative reduced examples.
The positives covered a record module, a qualified operator with
one or two inner holes, and an inner hole with a trailing hole.
The negatives covered a private operator, a second qualifier, an
ambiguous unqualified operator, sectioning a syntax declaration
and a proof of the unqualified result. In the last example, the
baseline accepted 1 instead of 6 for the qualified sum applied to
1, 2 and 3. The candidate rejected that equality and accepted 6.
An extra control with the ambient operator removed remains rejected
by the candidate although Agda accepts it. All 32 mixfix and 23
operator cases passed. The updated `operators.agda` passed Agda
with `--safe --double-check` and all four evaluators (51 definitions).

## Equal-output comparison

For Wide.agda below repeat the final three definitions with suffixes
0 through 127 on sum, one and ok. Both operators compute the same
function, so the baseline and candidate check equal results.
Agda accepted the workload with `--safe --double-check --no-libraries`.

```agda
{-# OPTIONS --safe #-}
module Wide where
open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
module Q where
  Hom[_][_,_] : Nat → Nat → Nat → Nat
  Hom[ a ][ b , c ] = a + b + c
Hom[_][_,_] : Nat → Nat → Nat → Nat
Hom[ a ][ b , c ] = a + b + c
sum0 : Nat → Nat → Nat
sum0 = Q.Hom[ 1 ][_,_]
one0 : Nat → Nat
one0 = Q.Hom[ 1 ][ 2 ,_]
ok0 : sum0 2 3 ≡ one0 3
ok0 = refl
```

Pass Wide.agda eight times in each invocation of
`/usr/bin/time -l ag2o check --safe --jobs 1 --eval-mode reference --diagnostics compact`.
Each operand reported 386 definitions in both builds. One warmup
pair preceded [eight measured pairs](pairs.csv), alternating the
order starting with the candidate.

| Build | Median wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| before | 0.06 | 0.05 | 23,166,976 | 607,935,633 |
| after | 0.06 | 0.05 | 23,076,864 | 608,101,324.5 |

Retired instructions rose 0.027%. Median wall and user times
were unchanged at the timer's resolution.
