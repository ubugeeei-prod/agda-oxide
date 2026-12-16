# Local function actions on points and paths

Compare `46f73c92` with isolated candidate `11bceddd` on an Apple M2
Max running macOS arm64. Build `agda-oxide/bin/agx.exe` with OxCaml
5.4.0+ox and two Dune jobs. Use fresh processes and `/usr/bin/time -lp`.

## Package check

Use [Cubical Mini at fba95bc96223](https://github.com/cmcmA20/cubical-mini/tree/fba95bc9622375fa5920851f13e7492f1adaf36e)
and its original library flags. From the fixture root use
`src/Foundations/Isomorphism.agda` for `FILE`.

```
agda --no-default-libraries FILE
ag2o check --jobs 1 --diagnostics compact --eval-mode MODE --include src FILE
```

Agda 2.8.0 accepted the source in an export of the pin. Adding
`--double-check` failed in the imported `Foundations/Prim/Extension.agda`
at 20.27 with `RelevanceMismatch`. The baseline Ag2O reference check
expected a point instead of a path at 101:34 in Isomorphism. The
candidate checked 66 definitions with byte-identical output in
all four modes, including the HLevel dependency. Single observations
cannot rank these modes.

| Mode | Wall seconds | User seconds | Peak RSS in bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| reference | 0.92 | 0.67 | 61669376 | 5379609491 |
| cached | 0.79 | 0.66 | 61833216 | 5374171239 |
| native | 0.83 | 0.68 | 61734912 | 5374896781 |
| projection | 1.15 | 0.66 | 61734912 | 5388893144 |

## Controls

Use the first [expression argument case](../../../../agda-oxide/semantics/elab/expressions/expression_arguments_test.ml)
as a standalone `--safe --cubical` module. Agda 2.8.0 with
`--no-libraries --double-check` and all four local modes agreed
on two successes and four rejections. Point and path actions pass.
Reversed endpoints, a missing path action, an unrelated Bool
argument and duplicate coherent path witnesses fail. For the missing
path action Agda reported a point mismatch and Ag2O reported missing
evidence. Each local result was byte-identical across the four modes.
Lint and the instances, expression, metas, elab, heads and head
application suites passed, including 567 named cases with differentials.

## Matching output

Run reference checks in baseline, candidate, candidate, baseline
order. Use the same fixture options for `Foundations/Equiv/Base.agda`.
For the standalone point action use the test above with module
name `Point` and omit `--include src`. All four outputs for each
input agreed byte for byte.

| Input | Wall seconds | User seconds | Peak RSS in bytes | Retired instructions |
| --- | --- | --- | --- | --- |
| Equiv/Base (56 definitions) | 0.22 0.22 0.23 0.23 | 0.21 0.21 0.22 0.22 | 37257216 37175296 37224448 37306368 | 2144420433 2140206192 2140594013 2141285005 |
| Point (10 definitions) | 0.00 0.00 0.00 0.00 | 0.00 0.00 0.00 0.00 | 11927552 11878400 11878400 11911168 | 48058446 47877371 47993602 48040970 |

Mean wall and user times were unchanged at this precision. The
instruction counts varied by less than half a percent on each
input. These short controls do not establish a speedup.
