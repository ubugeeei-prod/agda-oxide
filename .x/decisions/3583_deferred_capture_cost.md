# Leave deferred applications in captures to conversion

Equality's `Erased/Level-2` was recorded as checked and exhausted its
budget on main. With the [solution renaming](3575_bounded_solution_renaming.md)
applied to each earlier commit, every version up to `a6f393800` checked it
and `a32afaeba` did not. That change let direct capture comparison walk the
arguments of two distinct [deferred applications](3570_deferred_capture_arguments.md).

Restoring the earlier rule checks all 1,691 definitions again. Limiting the
walk to the first 1,024 steps of a comparison did not. Keep the walk for
equation keys only. Distinct pending cells in captures go back to ordinary
conversion, so this changes the work and not which terms are equal.
`Circle.Induction`, which motivated the walk, was still open with it.

`Modality/Basics` and `H-level/Truncation/Church` check with and without
the walk. `Erased`, which imports the restored module, now runs past it
and reaches 10 GB within 97 seconds without a verdict.
