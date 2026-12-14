# Localize two outstanding Cubical checks

Recheck Cubical f92da774 on 23f1343c. [Prior investigations](../bench/history/2026_12_14_cubical_blockers/README.md)
narrowed the cost of `Categories.DistLatticeSheaf.Base` to the 192-line
`where` block of `P→L`. The [new samples](../bench/history/2026_12_15_cubical_limits/README.md)
locate it at `coneOutCommutes cc∧Suc`, lines 296–358. All twenty sampled
stacks there include `Unify.lossy_compare`. Six include the comparison
on faces. The first question for an optimization is whether the same
comparison is repeated with unchanged faces and solutions. The
[GroupPath experiment](1343_grouppath_lossy_profile.md) describes why
skipping an image check unconditionally would be incorrect.

In `Data.Quiver.Reachability` the cost is in the local definition
`bound` at line 281. Its implicit argument triggers a full-context
metavariable assignment. The fallback from `Eval.quote_full_solution`
to `Rename.rename_full` is active on each sample, including two with
projected field transport. Two experiments extending existing reuse
did not finish this check at the default budget. Measure physical
identity and the reasons for falling back before growing a table.

Keep the evaluator, limits and accepted inventory unchanged. These
profiles describe incomplete checks.
