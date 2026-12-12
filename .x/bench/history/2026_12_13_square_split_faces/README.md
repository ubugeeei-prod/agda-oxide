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

## A path inside a point

The same protocol on c6261d36 and after [enclosing point refinement](../../../decisions/0900_nested_path_fields.md)
uses ObserveElim from [the square split](../../../decisions/0902_recursive_square_splits.md).
Both executables check the same seven definitions with equal output.
Across [nine pairs](nested.csv) median wall time was 0.52 → 0.51 s,
user CPU 0.50 → 0.49 s, peak RSS 79,200,256 → 79,216,640 bytes and
retired instructions 4,555,652,147 → 4,556,283,153.
The time difference is one clock tick. This tests the cost of
rebuilding the owner call on square faces, not a speedup claim.
