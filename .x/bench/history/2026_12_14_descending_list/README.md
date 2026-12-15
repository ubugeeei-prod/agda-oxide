# Recursive constructor transport in DescendingList

[Decision 1237](../../../decisions/1237_recursive_payload.md) · [Matched runs](pairs.csv) · [New success](examples.csv) · [Spine lengths](scaling.csv)

Use pinned OxCaml 5.4.0+ox on Darwin arm64. Both builds use
327e99f2 with the same pointwise equality postponement in
`Expression.waits_for_telescope` (expression.ml blob 5436d5a1).
The baseline was ag2o825. Recompile only eval.ml at the original
development flags and relink against the same compiled dependencies.
Use [Cubical f92da774](https://github.com/agda/cubical/tree/f92da774dd687f717fd0db4e095768e1b73c7a8f)
with its own library settings and default budgets.

```sh
/usr/bin/time -lp ag2o check --jobs 1 --eval-mode reference --diagnostics compact --include "$ROOT" "$ROOT/Cubical/Data/DescendingList/Properties.agda"
```

Alternate fresh processes in pairs. Discard one warmup pair. All eight
pairs gave byte-identical output with 71 definitions. Medians follow.

| Build | Wall ms | User ms | RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| Baseline | 925 | 895 | 165,502,976 | 8,536,236,730 |
| Changed | 935 | 895 | 165,273,600 | 8,537,059,961 |

Wall time grew by one timer tick with unchanged median user time.
Other checks ran concurrently. The change aims at compatibility.

Replace Properties with Examples in the command. The baseline failed
at line 88, column 13. All 80 definitions passed in the reference,
cached, native and projection modes. The four successful timings are
single runs and omit the shorter failing baseline.

## Package coverage

The two additions to the [previous 797 modules](../2026_12_14_nested_pair/checked.txt)
are `Cubical.Data.DescendingList.Examples` and its re-export
`Cubical.Data.DescendingList`. The second file has no local definitions.
Both imports pass with Agda 2.8.0 under the original library flags.
Passing the two files together to the command above in each of the four
evaluation modes produced identical output and no diagnostics.
The [inventory](checked.txt) now covers 799 of 1,257 files (63.56%).

## Independent controls

Use the four inputs from the [elaboration test](../../../../agda-oxide/semantics/elab/driver/elab_test.ml)
named “should transport a dependent field along its recursive predecessor”.
Use the indicated options and a module header matching the file name.
Run `agda --no-libraries --double-check --ignore-interfaces -i . FILE`
and each evaluator with `ag2o check --jobs 1 --eval-mode MODE FILE`.

Agda 2.8.0 and all four evaluators accepted the symbolic filler equation
and the concrete head computation. They rejected replacing the proof
with an independent proof (i1), returning 0 instead of 2 (i0), and
dropping the tail transport (i0). The previous evaluator failed the
symbolic equation. A 100-step limit on the positive control gave a
resource diagnostic.

## Spine growth

For the scaling input add zero and suc to the Nat import, replace
`empty : Good x nil` by `any : (xs : D) → Good x xs` in the prelude
and use this body in place of the tests.

```agda
push : D Nat → D Nat
push xs = cons 2 xs (any xs)
repeat : Nat → D Nat
repeat zero = nil
repeat (suc n) = push (repeat n)
test : headD (tr (repeat 256)) ≡ 2
test i = 2
```

Agda 2.8.0 accepted length 256. Substitute each measured length and
run the candidate in reference mode with `--max-steps 1000000`.
Length 512 completed and 1024 exhausted the reduced budget (exit 3).
Instructions grew from 111 million to 877 million over lengths 128
to 512, indicating superlinear work.

Keep the named push function when reproducing the shared tail.
Inlining it as `let xs = repeat n in cons 2 xs (any xs)` exposes
repeated evaluation of the producer. At length 32 both builds hit
a 500,000-step cap even with the outer transport removed.
