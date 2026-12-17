# Cubical rational instances and Serre homotopy groups

The [additional roots](additions.txt) raise the cumulative lower bound from
[    1014](../2026_12_17_cubical_ordered_rationals/checked.txt) to [    1023 of 1,257](checked.txt)
(81.38%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

A sweep of the modules missing from the earlier record found these nine
checking. Release 005e7af12 checked each of them again in a fresh process,
`ag2o check --jobs 1 --include . --diagnostics compact FILE` from the
Cubical root with the default budget of 100 million steps per module, on a
32-vCPU Blacksmith Testbox. The [integration](integration.tsv) table lists
the results and wall times. The [sources](sources.sha256) are the upstream
files at that revision, which Agda 2.8.0 checks as part of the library.
