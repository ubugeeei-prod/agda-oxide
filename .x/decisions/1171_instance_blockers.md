# Keep projected result families and defer instance dependency discovery

The last abstract helper in
`Cubical.Homotopy.EilenbergMacLane.GroupStructure` assigns a type to
`s` before its definition is checked. The type contains an addition
applied to two pointed maps evaluated at a point. Checking a function
obtained by projection can reach hidden argument insertion. The final
force there exposes the head needed to stop insertion, but also erases
the family call that determines the implicit parameters of addition.

Keep both the forced head and the final input to forcing in the existing
unboxed result. The checking path uses [the same family selection as
other applications](1151_blocked_calls.md) at the subtype comparison.
Inference and delayed law checks still receive the reduced head.
No signature or endpoint check changes. [Tests](../../agda-oxide/semantics/elab/declarations/pragmas_test.ml)
cover an index inferred from the projection, an implicit argument after
a visible argument, both boundaries, a hole and disabled lossy inference.

The resulting module exceeded the ordinary work budget. Sampling
showed instance searches repeatedly reading both sides of every
postponed equation to find the metavariables it depends on. A trial
that fails during comparison never wakes a constraint. A trial that
assigns only fresh parameters cannot wake an earlier equation either.

Use the current trial's solution trail to detect an assignment to
a metavariable that predates the candidate. Charge each visited entry.
At the first such assignment, roll the trial back, read the blocker
lists in the original state, then retry once. Share only these lists
among candidates for the same goal. This happens before recursive
instance search or extraction of the witness. Obtain blockers eagerly
under operand capture or rewriting. Resource exceptions still escape,
and the first trial's work stays charged.

The [instance tests](../../agda-oxide/semantics/elab/constraints/instances_test.ml)
exercise both candidate orders, no matching instance and an ambiguous
family. The [postponed equation test](../../agda-oxide/semantics/elab/constraints/metas_test.ml)
also checks an irrelevant instance. [Measurements](../bench/history/2026_12_14_instance_blockers/README.md)
include the unchanged module and equal-output controls. Collecting the
same dependencies across separate searches would need invalidation
across changes of solution and scope. That remains outside this change.
