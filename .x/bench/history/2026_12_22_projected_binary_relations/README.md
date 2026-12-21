# Recover the arguments of projected binary relations

The release at `3f8d7e45d` stopped at 1023:69 in TypeTopology's
`Locales.PatchProperties` with an unsolved argument. With the
change, all four evaluators checked 1,610 definitions at the
default limits. The reference run took 47.31 s wall and 47.12 s
user CPU. Agda 2.8.0 accepted the same pinned source in 12.68 s
wall with previously checked imports. The two ag2o builds do
different amounts of work on this input.

Lint, 2,517 named cases and all 30 module system HIR comparisons
passed. Nine negative controls with local predicates and record
parameters were rejected by both Agda and the release. The tests
exercise a swapped pair, an incomplete application, an oversized
spine, an image mismatch after a tentative assignment and a
dependent field which must remain unknown.

The [ABBA controls](controls.tsv) compare `tt372n` and `tt398n`
with the same outputs. The earlier binary at `19e07c4d4` has
identical processor sources to `3f8d7e45d`. Both release builds
used one job, compact diagnostics, reference evaluation, the
default limits and `OCAMLRUNPARAM=o=25`. Mean user seconds
changed from 1.745 to 1.730 for Substitution, stayed at 3.260
for Function-universe and changed from 2.755 to 2.750 for Bases.
Mean retired instructions changed by −0.19%, +0.007% and −0.02%.
Peak resident memory grew by 114,688 bytes and 16,384 bytes on
the first two inputs and was unchanged on the third.
