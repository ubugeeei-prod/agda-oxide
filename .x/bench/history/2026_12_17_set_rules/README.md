# Set rewrite rules under --prop

Each release process ran the [five chapter 40 inputs](inputs.txt) in order
100 times in a single invocation with `ag2o check --jobs 1 --eval-mode
reference --diagnostics compact --include .x/fixtures/owned/features`.
Compare the pinned OxCaml builds of 82be806b6 (prop) and this change
(set_rules). Each returned the same 500 lines. These controls exercise
ordinary rewriting without enabling propositions.

[Darwin time -l](controls.tsv) reported 0.53 seconds wall and 0.31 user
for each run, with maximum RSS of 26,886,144 bytes in both pairs. No
speedup is claimed.
