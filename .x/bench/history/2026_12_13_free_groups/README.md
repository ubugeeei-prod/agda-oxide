# Free groups

[709 prior paths](../2026_12_13_singletons/README.md) plus
`Cubical/Algebra/Group/Free.agda` give at least 710 of 1,257 files
(56.48%) on f92da774. Agda 2.8.0 and all four Ag2O evaluators checked
the module. Repeat at default limits with `ag2o check --jobs 1
--diagnostics compact --include ROOT ROOT/Cubical/Algebra/Group/Free.agda`.
The integrated reference build checked all 205 definitions in 1.03 user
seconds with 168,361,984 bytes peak RSS. Bouquet.Discrete still fails
to infer an implicit argument at line 65.

## Equal output

Take the first 137 lines of the file, rename the module to
`group_prefix` and inline the library options
`--safe --cubical --no-import-sorts -WnoUnsupportedIndexedMatch --guardedness`.
Run the same reference command under `/usr/bin/time -lp` on Apple
Silicon. Both builds checked 20 definitions. After warmup,
[eight alternating pairs](pairs.csv) gave these medians.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| 5a739f23 | 0.975 | 0.935 | 160,669,696 | 8,621,830,526.5 |
| Three fixes | 0.985 | 0.940 | 161,226,752 | 8,621,957,339 |

The candidate adds [pair recovery](../../../decisions/1114_projected_pair_variables.md),
[operator patterns](../../../decisions/1115_trailing_operator_patterns.md)
and [binder sort checking](../../../decisions/1116_pending_binder_sort.md)
to the baseline. The slight increase precedes the first failing definition
in that baseline. The full module also passed after integrating 3d94f03e.
