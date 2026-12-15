# Two-field transport in Cubical.Experiments.Generic

[Decision 1250](../../../decisions/1250_point_parameters.md) · [Addition](additions.txt) · [Target](targets.csv) · [Controls](cases.csv) · [Timings](pairs.csv) · [Lengths](scaling.csv)

Use OxCaml 5.4.0+ox on Darwin arm64. The baseline is ff85822a
(ag2o846, SHA-256
`bf3c67021ae48cb58f1f8c76a714cedaf7a4a3dbbdd36dc429d0e7db8b45aa05`).
Recompile the evaluator at the original development flags and relink
against the same compiled dependencies. The measured candidate
precedes a line wrap in a source comment.

The [checked list](checked.txt) combines the [previous 801 files](../2026_12_14_nested_points/checked.txt)
with this one additional module. That brings the lower bound to
**802 of 1,257** files (63.80%).

## Compatibility

Use [Cubical f92da774](https://github.com/agda/cubical/tree/f92da774dd687f717fd0db4e095768e1b73c7a8f)
with its library file and default budgets.

```sh
/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact --eval-mode MODE --include "$ROOT" "$ROOT/Cubical/Experiments/Generic.agda"
```

The baseline reported a typing error at 45:5. The changed evaluator
checked all 31 definitions in reference, cached, native and projection
modes. Compare exit status here, since the baseline stops early.
Agda 2.8.0 accepted a fresh copy of the same file in 63.49 seconds
at 515,194,880 bytes peak RSS with this command at the package root.

```sh
agda --no-default-libraries -i . Cubical/Experiments/Generic.agda +RTS -M600M -RTS
```

## Differential cases

Use the prelude from the [independent fields test](../../../../agda-oxide/semantics/elab/driver/elab_test.ml)
with safe cubical options. Match the module name to each case.
Check each separately in all four modes and with Agda 2.8.0 using
`agda --no-libraries --double-check --ignore-interfaces -i . FILE`.
The CSV gives exit codes. All four modes and Agda agreed on five
acceptances and six rejections. Four positive cases previously failed.

| Case | Declaration or variation |
| --- | --- |
| fields | `move` on two varying types at distinct levels |
| tails | `list` on a varying element type and a neutral tail |
| extent | `side` at a variable extent |
| nested | `check` on a singleton list of pairs |
| same | `same` below |
| neutral | Claim that transport on an arbitrary list of naturals is the identity |
| badtail | `drop` the transport of a neutral list tail |
| badhead | Transport `1 ∷ []` in `List Nat` at i0 and claim `2 ∷ []` |
| badpair | `wrong` leaves the first field unchanged at an unknown type |
| baddependent | `drop` in the dependent `Family` case |
| reindexed | `drop` in the parameter-swapping `Flip` case |

The [evaluator specification](../../../../agda-oxide/semantics/core/eval/eval.agda)
also passed Agda double checking and all four evaluators (1,127
definitions). The specification imports `unify.agda` from the same
directory. With `--max-steps 100`, fields exhausted the budget.

## Matched outputs

Use the same prelude, name the module `direct` and add the following.
Keep Box once. Repeat the signatures and clauses of same and single
128 times with suffixes 0 to 127. Agda double-checked the input.

```agda
data Box (A : Set) : Set where
  wrap : A → Box A
same : primTransp (λ _ → Pair Nat Nat) i0 (pair 1 2) ≡ pair 1 2
same i = pair 1 2
single : (A : I → Set) (x : A i0)
       → primTransp (λ i → Box (A i)) i0 (wrap x) ≡ wrap (primTransp A i0 x)
single A x i = wrap (primTransp A i0 x)
```

Run `/usr/bin/time -lp ag2o check --jobs 1 --eval-mode reference --diagnostics compact direct.agda`
in alternating fresh processes. Discard one warmup pair. The eight
measured pairs had identical stdout with 260 definitions. Medians
were as follows.

| Build | Wall ms | User ms | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| Baseline | 20 | 10 | 20,889,600 | 163,671,820.5 |
| Changed | 20 | 10 | 20,824,064 | 163,769,764.5 |

Median instructions grew by 0.06% and median RSS fell by 64 KiB.
An independent Agda run was active. These small differences do not
establish a speed improvement.

## Recursive tail growth

Use a separate safe cubical module with the indicated builtins.
Replace 256 by each measured length. Run in reference mode with
`--jobs 1 --max-steps 1000000 --diagnostics compact`.

```agda
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (i0; primTransp)
open import Agda.Builtin.List using (List; []; _∷_)
ones : Nat → List Nat
ones zero = []
ones (suc n) = 1 ∷ ones n
first : List Nat → Nat
first [] = zero
first (x ∷ _) = x
test : first (primTransp (λ _ → List Nat) i0 (ones 256)) ≡ 1
test i = 1
```

Agda double-checked length 256. The candidate reached length 16,384
within the reduced budget. Length 32,768 reported resource status 3.
The measurement includes construction of the input. It does not
identify which phase exhausted the budget.
