# Recursive constructor inputs in logrel-mltt

[Decision 1245](../../../decisions/1245_recursive_index.md) · [Regression test](../../../../agda-oxide/semantics/elab/expressions/heads_test.ml)

Use `LR=.x/fixtures/git/logrel_mltt` at `9d6e2900` and
`STD=.x/fixtures/git/standard_library/src` at `2a5a0dec`. Check each
original separately with the reference evaluator.

```sh
ag2o check --max-steps 300000000 --jobs 1 --diagnostics compact --include "$LR" --include "$STD" "$LR/Definition/Typed/Consequences/Substitution.agda"
ag2o check --max-steps 300000000 --jobs 1 --diagnostics compact --include "$LR" --include "$STD" "$LR/Logrel-MLTT.agda"
```

Before the change, `Substitution.agda` stopped at line 130 comparing
the identity with a substitution tail. It now checks 40 definitions
in 35.53 seconds with 651,624,448 bytes peak RSS. The root reaches
`Definition/Conversion/Symmetry.agda:42:52`, where an implicit argument
remains unknown after 44.00 seconds and 853,770,240 bytes peak RSS.
The [earlier run](../2026_12_14_local_synonyms/README.md) records the
Agda 2.8.0 result and the default step limit on a dependency. These
runs use a larger diagnostic budget and add no paths to coverage.

## Equivalent workload

Start `control.agda` with the following definitions.

```agda
{-# OPTIONS --safe --without-K #-}
module control where
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
data T : Set where
  var : Nat → T
  unit : T
Sub : Set
Sub = Nat → T
cons : Sub → T → Sub
cons σ t zero = t
cons σ t (suc i) = σ i
tail : Sub → Sub
tail σ i = σ (suc i)
data Well : Sub → Set where
  ident : Well var
  consW : {σ : Sub} → Well (tail σ) → Well σ
```

Append the following pair of lines and a blank line for each integer
`N` from 0 through 1199.

```agda
testN : (σ : Sub) → Well (tail σ) → Well σ
testN σ p = consW p
```

Agda 2.8.0 accepted this file with `--no-libraries --double-check -i .`.
Each [sample](samples.tsv) used a fresh process on arm64 macOS with
the pinned OxCaml compiler. All ten invocations reported the same
1,209 definitions with
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact control.agda`.

| Binary | SHA-256 |
| --- | --- |
| 835 before | `b0dc6c48cab9afd5eb6d00aa2ad8394638ab4b569fcf718b75d96199e607cfbc` |
| 836 after | `b58cb4809d1ae5cc26f946aeb720b834e1ec4a731b5d17905f5848f3e3e6759e` |

| Median of five runs | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.04 | 0.04 |
| User seconds | 0.02 | 0.02 |
| Peak RSS bytes | 23,445,504 | 23,773,184 |
| Retired instructions | 389,633,438 | 386,801,448 |

The median peak rose by 320 KiB and instructions fell by 0.73%.
The wall times give no evidence of a speedup.

## Differential checks

The [exit codes](cases.tsv) cover 20 small programs with
`--safe --without-K`. Run Agda as above and use
`ag2o check --jobs 1 --diagnostics compact --eval-mode MODE FILE`.
Build 835 accepted five programs in reference mode. In 836 all four
modes produced identical output, accepting eleven of the twelve Agda
acceptances and rejecting all eight Agda rejections. With the single
`Ready` declaration both builds exhausted 500 steps with status 3
and passed with 1,000 steps.

For `WellC`, use the control prefix and the following declaration.
The `Match` variant also checks that the inferred application reduces
to the explicitly indexed one by `refl`.

```agda
test : (t : T) → Well (cons var t)
test t = consW ident
```

The native regression uses a context indexed by its length. It covers
`Indexed`, `WrongPremise`, `HeadBad` and `IndexHole`. For `IndexHint`,
change only the positive clause to
`test {u = u} i = extend {A = u} {σ = cons var c} i refl`.
Agda accepts it. Both builds still reject the recursive argument when
these implicit fields are written out.
