# Reflect closed record bindings as single clauses

The ring solver asks `getDefinition` for a closed bundle so it can inspect
its fields before reducing them. For a direct record constructor body,
quote the checked syntax with its solved metas and return one clause
with an empty telescope and no patterns. Evaluating the fields first
could erase the names the tactic needs.

Keep the existing projection case. Withhold generated copattern trees,
sealed declarations, applied copies and bodies with module parameters.
The native tests check field order, name identity and refusal to expose
auxiliary calls. The safe Agda witness and all four local evaluators
agree on a direct record queried under a binder.

The pinned `Tactic.Solver.Ring` now reaches an allow-list for reducing a
projection at line 43. Can we implement that operation without unfolding
the selected field? No package success is counted here.

See the [measurements](../bench/history/2026_12_21_closed_record_clauses/README.md).
