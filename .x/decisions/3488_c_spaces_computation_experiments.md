# 3488. Check C-Spaces computation experiments and their index

Count the computation experiments and the importing index after
[pruning solved inputs](3486_solved_constructor_inputs.md) and
[scanning earlier applications](3487_earlier_solved_applications.md).
The experiments include all seven modulus computations. The index
has no declarations of its own. Both pinned sources passed Agda
2.8.0 and all four evaluators.

The enclosing `C-Spaces.index` still exhausts the checker budget
in `UsingFunExt.UCinHAOmega`. That previously counted module also
failed alone at `aafb71ac4`, before these two changes. What changed
since the [earlier check](../bench/history/2026_12_21_unique_call_inspections/README.md)?
The total remains cumulative across revisions. See the
[measurements](../bench/history/2026_12_22_c_spaces_computation_experiments/README.md).
