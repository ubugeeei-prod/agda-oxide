# The dependent split in Cubical.HITs.Torus

[Decision 1263](../../../decisions/1263_torus_path.md) · [Additions](additions.txt) · [Upstream runs](targets.csv) · [Controls](cases.csv) · [Prefix](pairs.csv) · [Repeated split](stress.csv)

The [806 checked files](checked.txt) cover at least 64.12% of 1,257
upstream sources. Replaying 126 roots and import groups covered 831
entries including duplicates. The set includes all [803 previous
files](../2026_12_14_cast_projection/checked.txt) and the three additions.

## Compatibility

Use [Cubical f92da774](https://github.com/agda/cubical/tree/f92da774dd687f717fd0db4e095768e1b73c7a8f)
with its library flags. The measurements used OxCaml 5.4.0+ox on
Darwin arm64. Relink the evaluator and unifier against the same
development build objects as ag2o877, based on 84dbc21c with
concurrent JIT and elaboration work.

| Build | SHA-256 |
| --- | --- |
| Baseline | `a25f9e0c3e81ad7b68a0454a03e32303fe90279590a3657c1a0fe0e9610fb527` |
| Changed | `72c7139be5aad0f0256e54720c19aa3a9bf0d3428e3d220e923be9494279e3be` |

Check each file in additions.txt at default limits. Run the second
command from the package root with Agda 2.8.0.

```sh
/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact --eval-mode MODE --include "$ROOT" "$ROOT/$FILE"
agda --no-default-libraries -i . "$FILE" +RTS -M600M -RTS
```

The reference baseline stopped in Torus.Base at 134:31 on each
invocation. With the evaluator change alone the first failure moved
to 140:25. Supplying `(λ j k → line2' j)` as the second argument
of `∙v≡∙v'` there and `(λ j k → line1' j)` at 144 made all 29
definitions check. With the unifier change the original files passed
in all four modes and Agda. Torus reexports the base module and has
no local definitions. Papers.Synthetic checks 15 local definitions.
Compare exit status here since the baseline stops early.

## Isolated tests

Use the [two elaboration tests](../../../../agda-oxide/semantics/elab/driver/elab_test.ml)
for the filler and square. Run each case separately with the first
test's prelude through `step` and `--safe --cubical`. Include the
second test from `refl` onward for square cases. Set the module
name to the case. Use all four modes without the package include
and `agda --no-libraries --double-check --ignore-interfaces -i . FILE`.
The CSV gives exit codes. Agda and all changed modes agreed on six
successes and four rejections. Five positives had failed before.

| Case | Observation |
| --- | --- |
| positive | Compare the image of the composition to the explicit step |
| point | Apply both paths to a coordinate before comparison |
| bad | Replace the result by a constant path at the box |
| walls | Replace the extent of the result composition by zero |
| square | Infer the square with a path result |
| swap | Reverse the equation in square |
| sqfun | Use an interval function as the result of extend |
| first | Replace the left edge in sqfun by the nonconstant loop |
| last | Replace the right edge in sqfun by the nonconstant loop |
| concrete | Supply `(λ i k → l i)` explicitly in square |

Agda reported unequal terms on all four negatives. The checker
rejected the two bad square edges with unresolved metavariables and
the other two cases on conversion. With `--max-steps 100` positive
reported resource exhaustion and exited with status 3.
[eval.agda](../../../../agda-oxide/semantics/core/eval/eval.agda) passed
Agda double checking and all four modes (1,142 definitions).

## Preserving lossy inference

The timings and targets above measured the initial implementation.
Replay of previously checked roots exposed an inference regression
in `Cubical/HITs/James/Inductive/Coherence.agda`. Ag2o877 checked
51 definitions and ag2o880 stopped at 490:32. Relink ag2o880 after
restricting the new square assignment to unique inference
(SHA-256 `d96657f0296509d58eaefc1098cfa7d9801a4933368221f1d6444b70f5d362a2`).
All four modes then checked the 51 definitions and all three new roots
[in each replay](final_targets.csv). All ten differential cases retained
their outcomes in all four modes.

The [lossy cube test](../../../../agda-oxide/semantics/elab/driver/elab_test.ml)
isolates the final reorientation with a constant result family.
Check it with `--safe --cubical --lossy-unification`. Agda 2.8.0
double-checked it. Ag2o877 accepted it and ag2o880 left the first
path argument of `make` after `a'` unresolved. The restricted version
checked all five definitions in all four modes.

On the [same repeated input](repair_stress.csv) as below, eight
paired checks against ag2o880 produced identical output. Median
instructions increased 0.23% and peak RSS rose 0.085%. Median wall
time changed from 45 to 50 ms at 10 ms timer resolution.

## Equivalent outputs

Check the first 104 lines of Torus.Base in `torus_prefix.agda`,
renaming the module to `torus_prefix` and preserving the library
flags. This checks 23 definitions. For the second input, use the
first test prelude in module `observe` and repeat the following
signature and clause with suffixes 0 to 127. Agda double-checked this
input, which checks 135 definitions.

```agda
test : (i : I) → follow (box i) ≡ follow (box i)
test i j = follow (box i)
```

Use the reference command above without the include for observe.
Alternate fresh process order after one discarded warmup pair and
compare stdout byte for byte on each pair. The table reports medians.

| Input | Pairs | Wall seconds | User seconds | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Prefix before | 4 | 7.765 | 7.365 | 490,627,072 | 63,493,328,004.5 |
| Prefix after | 4 | 7.230 | 6.960 | 490,356,736 | 63,495,624,358 |
| Observe before | 8 | 0.030 | 0.010 | 18,882,560 | 191,803,611.5 |
| Observe after | 8 | 0.045 | 0.025 | 19,185,664 | 296,454,821.5 |

The repeated equality used to compare two identical blocked calls.
Computing the dependent composition adds 54.6% median instructions
and 15 ms to that input. Peak RSS rose 1.6%. The prefix used 0.004%
more instructions and 0.055% less peak memory. Concurrent load
varied between pairs, so the elapsed times give no clear speedup.
