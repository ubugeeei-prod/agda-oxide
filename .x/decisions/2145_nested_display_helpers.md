# 2145. Check helper displays independently of declaration order

Kitcat's `Core.Kan` prints a primitive application through `hcom` and a
subsequent application of `hcom` through `hfil`. Both displays mention
a qualified helper in the left pattern. The second target is declared
later than the source, so declaration order alone cannot exclude a
cycle.

Following Agda 2.8.0's `checkDisplayPragma` and `addDisplayForm`, check
the scope of the pattern and the names used on the right. Resolve the
head, nested helpers and target to unambiguous definitions. Require
a nested helper under the target's name or module. Accept explicit
or hidden names and wildcard patterns, with at most eight arguments
in each group. A repeated pattern variable may occur several times
on the left. The right side must name every distinct variable exactly
once. These are display expressions, so no function argument is
evaluated or type checked to determine its printed form.

Each admitted right side has one global head. Follow every previously
recorded alternative for that head, including imported edges, before
adding the new one. A visited set bounds expansion to once per vertex.
Charge the checker for each checked duplicate, traversed edge and
pending vertex. Only publish an edge after the search succeeds. Fork
the table with the session and share immutable adjacency lists.

The [specification](../../agda-oxide/semantics/elab/declarations/display_forms.agda)
proves that adding an edge with no return path preserves acyclicity.
The theorem assumes a correct reachability result. Executable tests
exercise self-cycles, reverse orders, branching, a three-name cycle,
missing helpers, unused variables, unresolved right sides and replay
of distinct roots after an import. The cache tests include a rejected
root and both checkpoint representations.

[Fixture boundary and equivalent control](../bench/history/2026_12_16_kan_boundaries/README.md)
