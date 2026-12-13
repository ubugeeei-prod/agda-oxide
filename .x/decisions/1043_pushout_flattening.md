# Check pushout flattening and its inverse laws

In HITs.Pushout.Flattening, splitting the first field of a dependent
pair on a path constructor introduces a coordinate after the second
field. The second field's type can now refer to that coordinate.
When a face fixes it, scan for an earlier definition that mentions
the coordinate and refresh from the earliest such slot. Exclude
unrelated rigid variables and constants before quoting candidate
definitions. Refreshing every earlier definition raised the cost of
unrelated systems.

An equation such as `(i ∨ ~ k) = i0` fixes two coordinates at once.
Check both expressions against the interval. For a compound left
side, normalize it or its negation according to the endpoint.
Require a single nonempty conjunction of bound rigid variables.
Use the existing clause machinery to check consistency, exact extent
and agreement on overlaps. Leave disjunctions and opaque atoms
unsupported. The previous test rejected even `(i ∧ j) = i1`,
which Agda 2.8 accepts.

For an unindexed higher inductive split with a constant record
motive, compare the stuck application with the expanded primComp.
Require an exposed tree of argument bindings ending in a split on
the last argument with a path branch. Apply the actual prefix to
the declared type and recover the universe of the eta record.
Use the evaluator's heterogeneous composition with the function
applied to both the sides and the base. Compare the level, carrier,
extent, restrictions and base. This case only runs against an hcomp
with a transported base. Ordinary record compositions keep the
[bounded comparison](1038_composition_cost.md).

[Upstream checks, negative cases and timings](../bench/history/2026_12_13_pushout_flattening/README.md)
cover these rules. The path induction principle in
HITs.Pushout.KrausVonRaumer remains open.
