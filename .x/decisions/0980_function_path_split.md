# Split an argument of a path between functions

In Cubical.HITs.Interval.Base, `intervalEta` first binds the interval
of a path between functions. It then splits the argument of those
functions into two points and an edge. The checker used to reject
the split whenever there was any outstanding boundary.

Distinguish an interval bound by the definition from coordinates
introduced inside constructor patterns. With one outstanding boundary,
allow the [newest direct argument](0889_nested_path_splits.md) to split
when the interval belongs to the exposed arguments. The outer check
applies each endpoint function to the refined arguments in order.
The inner check still restricts the constructor coordinate and runs
the corresponding point branch. Nested constructor boundaries and
multiple open function paths remain outside this rule.

Agda 2.8.0 and all four agx modes accepted the original ten definitions
and the re-export. On two smaller examples, with and without an
intervening Boolean argument, Agda double-checked the computation in
the interior. All five checkers rejected the four independent changes
to the inner and outer endpoints and a missing branch in each example.
The [tests](../../agda-oxide/semantics/elab/datatypes/datatypes_test.ml) use two
parallel edges so agreeing at the points alone cannot suffice.

[Paired measurements](../bench/history/2026_12_13_function_path_split/README.md)
compare the equivalent local helper on both builds.
