# Keep a named branch's centre visible to its path field

[Aligning the implicit parameters](2393_nested_projections.md) let
both nested projections of isContr-↓∙ meet. Its centre was still
opaque at i0 because the enclosing pair was split by projection.

For a [complete run of nested pairs](2346_nested_pair_branches.md),
look through named implicit variables before the single constructor.
Leave the telescope intact for the ordinary merge, including its
capture, coverage and path checks. A hidden constructor pattern
cannot stand in for a variable. The executable regression exercises
this scheduling decision, which is outside the pair model.

The new case, spelling out both parameters in all clauses, omitting
both, one named parameter, renamed bindings and an auxiliary eliminator
agree with Agda 2.8.0 in all four modes. Three wrong paths still fail.
A variant with leading explicit arguments still fails only in Oxide.
EilenbergMacLane.Properties now reaches a blocked numeral at 625:68.
See the [measurements](../bench/history/2026_12_17_named_branch_centres/README.md).
