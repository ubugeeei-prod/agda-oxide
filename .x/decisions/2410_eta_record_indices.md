# Retain structural fields at the root of a refined index

In Tactic.Nat.Subtract.Exp a view on a pair reveals lists inside an
atom. A recursive call uses one of those lists. The branch metadata
discarded the entire pair because the eta record was at the root of
the solved index. Replacing the pair with a datatype made the reduced
example pass.

Apply the [nested shape rule](1981_nested_eta_index_shapes.md) at the
root as well. Require a saturated constructor with structural fields
and keep excluding coinductive and non-eta records. The termination
comparison still assigns the record zero offset. In particular, a
view that reveals `row (suc n)` permits recursion on `row n` and
rejects recursion on `row (suc n)`. Pinned Agda 2.8.0 with double
checking agrees on both reduced cases. Rebuilding the original list
around the pair also fails termination in both checkers.

The termination and datatype suites pass. See the [ByEq control](../bench/history/2026_12_17_eta_indices/README.md).
The next failure in Subtract.By involves a reflected trial with
outstanding constraints. Its rollback and settlement remain open.
