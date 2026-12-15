# Verify face order and rollback for nested path assignments

[0844](0844_nested_path_assignment.md) collects path applications from
the outside in. The assignment can solve more metavariables while
checking the resulting faces. A failure on the last face must undo all
those changes as well as the original candidate.

The [specification](../../agda-oxide/semantics/elab/constraints/metas.agda) separates
three obligations in `PathAssignment`.

* `Levels.sound` and `Levels.complete` characterize the level check on
  bare rigid variables. Interval levels descend consecutively from
  the newest variable. Every argument already on the metavariable is
  older than the collected interval variables. An empty suffix models
  reaching that metavariable.
* `paired` shows that reversing the dimensions preserves each pair of
  face checks in endpoint order. `Trial.all-faces` proves that every
  dimension of a committed assignment passed both checks. The second
  check sees the updates of the first.
* `Trial.sound` and `Trial.complete` relate successful runs to traces
  of successful checks. Assuming each individual change can be undone,
  `mismatch-restores` and `waiting-restores` prove that the entire
  rollback-sensitive state is restored. A pending equation prevents
  commitment even if all later checks succeed. A later mismatch takes
  precedence over a pending equation.

Agda 2.8.0 and agx check these results and a concrete square instance
that pushes one entry for each tentative change. It checks both ways
of failing on the second dimension after the first dimension passed.
The model leaves work charges outside the restored state. It assumes
the outcomes of assignment and conversion and the single-change undo
law. Connecting those assumptions to the mutable solver, including
exception paths, remains open.
