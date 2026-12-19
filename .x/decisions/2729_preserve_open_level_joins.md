# 2729. Keep joins open without evidence from a type

Withdraw [2726](2726_reciprocal_level_joins.md). The two bounds imply a
mathematical equality, but inferring an implicit argument from them changes
which programs check. As [2126](2126_solution_universes.md) describes,
Agda 2.8.0 leaves the level open in the select example in
[metas_solutions_test](../../agda-oxide/semantics/elab/constraints/metas_solutions_test.ml).

[CI on aca9c2240](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/50457618828)
caught this on both architectures. A fresh Agda run reproduced the unsolved
constraints. Restore the pre-change unifier, exercise both equation orders
as negative tests and retain the guarded and mismatched cases. Withdraw
Logic.Omniscience from the ledger pending an independent source of type
information. The remaining cumulative count is 7,295 of 12,343.
