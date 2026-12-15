# Applying a wrapper that exports a nested record module

Eight alternating process pairs compare 9a4cbf633 (combo) with the
ordinary-copy change (fc1) using the pinned OxCaml development build
and ag2o check --jobs 1 --diagnostics compact. In the regression example
use the original module name R and repeat the last module application
and function 240 times with fresh names. Project with Applied.M.R.a r
so that both versions can check all 963 definitions. Agda 2.8.0 also
accepts the input. Each pair produced byte-identical stdout.

The [samples](foreign.csv) from macOS time -lp give 0.01 seconds mean
wall time for both, below useful precision for timing comparisons. Mean
retired instructions rose 0.07% and peak RSS fell 0.13%. The new receiver
application itself failed on the baseline, so these results cover the
shared copy path only.
