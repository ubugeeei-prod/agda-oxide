# Reuse repeated rigid arguments after a local solve

A rigid head can take a shared tree as two nonadjacent arguments.
The walk in Diagram.End.Parameterized repeatedly descends through
rigid applications after three assignments have disabled opening
reuse. A comparison of two independently built trees can visit
each path even when each tree has only one child per depth.

Admit successful comparisons of applications of the same rigid
variable to the existing eight-entry table after a solve in unique
mode outside Cubical. Keep the level, ordered graphs, origin,
inversion, stack margin and solution checks. Nothing from a failed
comparison, a solution change, a rollback, an observed argument
depth or a new obligation is eligible. The table ends with its
equation.

Allow a rigid comparison costing at least 2,048 steps to fund
probes. Limit failed probes together to half the original work or
8,192 steps, whichever is smaller. Other admissions already cost
at least twice that maximum. Retain the existing overall search
limit. This catches the first expensive shared subtree before the
next duplications can consume a small checking budget.

Before the change, comparing two depth-15 trees after a local
solution exhausted 16,384 steps. With the change, all four modes
check the equal applications and reject a changed final argument
within that same total budget. The test also checks the argument
depth and the pending queue.

The two control series gave identical outputs per module. Before
the [fixture move](3809_rigid_tree_fixture.md), the combined check
passed 804 safe specifications and 10,163 native tests. After the
move, the incremental check passed the specifications and reran
all 458 unification cases. The
[package replay](../bench/history/2026_12_23_rigid_argument_trees/README.md)
still stops in the end proof. Can the enclosing call avoid comparing
the same arguments through different closure environments?

See the [control measurements](../bench/history/2026_12_23_rigid_argument_trees/README.md).
