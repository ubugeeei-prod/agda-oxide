# Instance trials after solving a path family

## Original module

Use Cubical Mini `fba95bc9622375fa5920851f13e7492f1adaf36e` and
`src/Foundations/Path/Reasoning.agda`, SHA-256
`b41a95210c75af18d97d18a36ad18c95b7a4aff6da0926cdbda7f5a6e6eda45c`.
Agda 2.8.0 accepted the module with `--no-default-libraries`.
On 4b54548a the search at 50:34 left both candidates in scope.
With the isolated change all modes checked 19 definitions and
produced byte-identical output.

```sh
/usr/bin/time -lp "$EXE" check --jobs 1 --diagnostics compact \
  --eval-mode "$MODE" --include src src/Foundations/Path/Reasoning.agda
```

| Mode | Wall s | Peak RSS bytes | Instructions retired |
| --- | ---: | ---: | ---: |
| Reference | 0.93 | 42172416 | 2657747489 |
| Cached | 0.27 | 42156032 | 2633699516 |
| Native | 0.29 | 42205184 | 2633296979 |
| Projection | 0.27 | 42123264 | 2641210762 |

## Equal-output comparison

Use pinned OxCaml 5.4.0+ox and Dune on a shared Apple M2 Max.
Run the reference command in fresh processes in A, B, B, A order
with 4b54548a (A) and the isolated change (B). First pass the
[65 verified Cubical Mini files](../2026_12_16_mini_groupoid/current.txt)
together in listed order. Then use a scratch copy of the original
module as `src/RDirect.agda`. Rename the module to `RDirect` and
replace `ap sym` on line 50 with `ap symₚ`. Agda accepted this
control, SHA-256
`ea46a938604fdfc45c238f6b73bc233e404db249bd9103dd66ff004c3bcca109`.
Outputs were identical across builds on each workload.

| Inputs | Build | Wall s | Peak RSS bytes | Instructions retired |
| --- | --- | ---: | ---: | ---: |
| 65 verified paths | A | 1.63, 1.69 | 92422144, 93077504 | 15190542731, 15196914925 |
| 65 verified paths | B | 1.64, 1.63 | 96010240, 96813056 | 15102860384, 15103718261 |
| RDirect | A | 0.28, 0.28 | 42385408, 42352640 | 2651060896, 2647400086 |
| RDirect | B | 0.28, 0.28 | 42074112, 42188800 | 2628844798, 2633387778 |

Mean retired instructions fell by 0.60% and 0.68%, respectively.
Peak RSS on the 65 paths increased by 3735552 bytes. These two
samples per build do not explain that increase.

## Controls

Use the higher-order path example in `instances_test.ml` with
`ap sym h` and `ap sym (sym h)`. Remove the incoherence pragma or
add a duplicate coherent witness. Repeat with the fallback using
an extra unary operation instance instead of identity. All four
positive and four negative examples agreed with Agda 2.8.0
`--no-libraries --double-check` in every mode.

Lint, 116 instance cases, 111 meta cases, 136 elaboration cases
and both level and interval differentials passed. Agda double-checked
the accompanying model and Ag2O checked 206 definitions in reference mode.
