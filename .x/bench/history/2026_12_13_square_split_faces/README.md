# Recursive square split control

Repeat the [ObserveBinary protocol](../2026_12_13_nested_path_splits/README.md)
at ff0fa3d9 and after enabling recursive square splits. Both development
executables use the pinned compiler. The input includes propositional
truncation recursors through line 40 of Properties in Cubical f92da774.
It exercises ordinary path splits and termination checking. Every
fresh process succeeds on the same three definitions with identical
output. Other builds ran concurrently.

| Median of [nine alternating pairs](samples.csv) | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.45 | 0.45 |
| User CPU seconds | 0.43 | 0.43 |
| Peak RSS bytes | 74,989,568 | 75,317,248 |
| Retired instructions | 3,978,388,367 | 3,980,353,702 |

The changes cost 320 KiB in median peak RSS and 0.05% in instructions
on this control. Keep them to check additional definitions. A square
recursor itself fails on the baseline, so its time is excluded.
