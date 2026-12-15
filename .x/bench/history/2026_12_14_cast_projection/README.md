# Cast projection in Cubical.Experiments.HoTT-UF

[Decision 1257](../../../decisions/1257_cast_projection.md) · [Addition](additions.txt) · [Target](targets.csv) · [Controls](cases.csv) · [Repeated projection](stress.csv) · [Equality.S1](pairs.csv)

The [803 checked files](checked.txt) include all
[802 previous files](../2026_12_14_point_parameters/checked.txt) and the
new experiment. This brings the upstream lower bound to **803 of 1,257**
(63.88%). On the combined build, 123 invocations checked individual
roots and import groups covering 828 entries. Deduplication by module
path recovered the exact list with no missing or extra paths.

## Compatibility

On Darwin arm64 with OxCaml 5.4.0+ox, recompile the evaluator and
relink using the same development build objects. The matched baseline
is ag2o865 (f982c694 with concurrent signature and unification work).
The binaries have the following SHA-256 digests.

| Build | SHA-256 |
| --- | --- |
| Baseline | `23a1ec33209bf382807a59ca63cc798a53b26bf88b34f8e33a1c8da6be396287` |
| Changed | `e3b1b50a4c8dca67269811c86b6c86ef14d7e09abe49bc241ed1710487429dda` |

Use [Cubical f92da774](https://github.com/agda/cubical/tree/f92da774dd687f717fd0db4e095768e1b73c7a8f)
with its library flags and default resource limits.

```sh
/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact --eval-mode MODE --include "$ROOT" "$ROOT/Cubical/Experiments/HoTT-UF.agda"
```

The reference baseline stopped at 93:7. All four changed modes
checked all 11 definitions. The baseline failed early, so compare
status only. From the package root Agda 2.8.0 accepted the module
with the following command.

```sh
agda --no-default-libraries -i . Cubical/Experiments/HoTT-UF.agda +RTS -M600M -RTS
```

An upstream run with `--double-check` stopped in the imported
`Cubical/Foundations/Prelude.agda` at 588:39 with `[ShouldBePath]`.
The separate fixtures and specification passed double checking for
the positive cases.

## Differential checks

Use the [cast test](../../../../agda-oxide/semantics/elab/driver/elab_test.ml)
prelude with `--safe --cubical`, changing the module name for each
case. Run each separately with `agda --no-libraries --double-check --ignore-interfaces -i . FILE`
and the four checker modes above without the package include.
The CSV records exit codes. Agda and every changed mode agreed on
six successes and nine rejections. Agda reported unequal terms for
all nine. Five positive cases previously failed.

| Case | Observation |
| --- | --- |
| first | First projection at Nat on a neutral pair |
| functions | Function endpoints and a concrete natural number |
| simple | Use `{x} refl` in place of `(toEq p)` in first, omitting y and p |
| neutral | Use an arbitrary equality proof |
| payload | Start the transport with an arbitrary loop proof |
| second | Observe an abstract second component |
| unknown | Observe an abstract first component |
| wrong | Require the successor of the original field |
| branch | Apply an arbitrary function to the branch result |
| whole | In second compare the two pairs directly |
| swapped | Select the second parameter of a record with a single field |
| changed | Make the selected parameter abstract |
| hit | First projection at Circle on a neutral pair |
| hitbad | Identify the neutral projection with the base point |
| hitpoint | Project a loop at an interval variable |

The [evaluator specification](../../../../agda-oxide/semantics/core/eval/eval.agda)
also passed all four modes with 1,135 definitions. With
`--max-steps 100`, first exhausted the budget and exited with status 3.

## Equivalent outputs

Use the same prelude in module `observe`. Repeat the following
signature and clause 128 times, suffixing each name with 0 to 127.
Agda double-checked the input.

```agda
test : {A : Set} {x y : A} (p : Path x y) (P : A → Nat → Set) (u : Σ Nat (P x))
     → fst (move (λ z → Σ Nat (P z)) (toEq p) u) ≡ fst (move (λ z → Σ Nat (P z)) (toEq p) u)
test p P u = refl
```

Use reference mode in the command above with this file and without
the include, then with the original include and
`Cubical/Data/Equality/S1.agda`. Alternate the order of fresh
processes after one discarded warmup pair. Compare stdout byte for
byte on each pair. All checks agreed on 130 and 16 definitions
respectively. The table gives per-build medians.

| Input | Pairs | Wall seconds | User seconds | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: | ---: |
| observe before | 8 | 0.030 | 0.020 | 21,659,648 | 200,619,156.5 |
| observe after | 8 | 0.035 | 0.020 | 21,577,728 | 201,963,230 |
| S1 before | 4 | 7.575 | 7.195 | 453,943,296 | 61,227,549,278 |
| S1 after | 4 | 7.320 | 6.960 | 455,237,632 | 61,236,393,356 |

Resolving the formerly stuck projection adds 0.67% median
instructions in the repeated input. Its median wall time rose by
5 ms with 10 ms timer resolution. S1 used 0.014% more instructions
and 0.29% more peak memory. Wall time varied with concurrent load.
