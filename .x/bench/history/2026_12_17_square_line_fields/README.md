# Splitting a field of a line after a square

Compare 67a4fe4c2 (branch23c) with the [face rule](../../../decisions/2395_square_line_fields.md)
applied (faces23d). The [samples](runs.tsv) use pinned release OxCaml
on a shared Apple M5 Pro and fresh processes from Cubical f92da774.

    /usr/bin/time -lp ag2o check --jobs 1 --include . --diagnostics compact Cubical/PATH.agda

The two ABBA controls produced identical stdout across builds.
For HITs.Torus.Base and HITs.Susp.Properties respectively, mean
elapsed time changed −0.76% and −4.75%, user CPU +0.12% and +0.29%,
maximum RSS +0.29% and −0.01%, retired instructions −0.04% and
−0.05%. The sample is too small for a speed claim.

The new [regression](../../../../agda-oxide/semantics/elab/constraints/indices_test.ml)
checks 12 definitions with --eval-mode MODE --max-steps 705 and
reports resource exhaustion with 704 in each mode. Additional probes
replace the constant function with either projection. Both pass.
Reversing the inner and outer line coordinates, replacing the inner
line with a, or repeating either square coordinate fails as expected.
