# Closing dependent transport lines

[Decision 2359](../../../decisions/2359_dependent_transport_lines.md)
compares c094d3062 (rl17b) with the changed evaluator (sm17h).
These are fresh processes on Apple M5 Pro with the pinned release
compiler and Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.

## Suspension map prefix

Copy lines 1–570 of `Cubical/Homotopy/Group/SuspensionMap.agda` into
`Prefix.agda` in a separate directory. Change only the module name to
`Prefix`, copy the upstream library file and use
`ag2o check --jobs 1 --include CUBICAL --include . --eval-mode MODE --diagnostics compact Prefix.agda`.
Agda 2.8.0 checked this prefix with `--no-default-libraries` and
the pinned import tree.

The baseline [run](prefix.tsv) was stopped when sampled RSS exceeded
4,200,000 KiB. Its counters cover only partial work. All four changed
runs completed with 72 definitions. The complete SuspensionMap file
still exhausted its 100 million step budget, as did RingLaws and
TensorProduct. No new root is counted here.

## Complete controls

[Measurements](controls.tsv) use `ag2o check --jobs 1 --include . --diagnostics compact FILE`
at the Cubical root. Both builds gave identical output in ABBA order.
Mean changes for `Cubical/Homotopy/Group/Base.agda` were −24.16% wall,
−13.79% user, −11.84% peak RSS and −12.38% retired instructions.
For `Cubical/ZCohomology/Groups/Wedge.agda` the figures were −16.89%,
−12.55%, −5.83% and −11.07% respectively. Builds and other checks
overlapped the runs, with wall times of 30.50 and 40.33 seconds even
on the same Base baseline.
