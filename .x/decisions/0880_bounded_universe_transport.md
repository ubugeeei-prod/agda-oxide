# Bound universe transport over dependent function lines

After [three-edge transport](0871_universe_transport.md),
`Cubical.Foundations.Cubes` exhausted the default step budget. Disabling
only the new reduction at `990ae8e1` restored all 42 definitions. Both
recent operand planning changes stayed enabled.

`Cubes.HLevels` expresses a filling property as a composite path of
dependent function types. Eagerly expanding each edge opens function
transport, whose result family substitutes a transported argument.
Further compositions can duplicate that work. Keep the original
transport neutral when the base at the fresh point is a function whose
codomain mentions its binder. The evaluator test distinguishes this
case from an ordinary arrow, which still reduces. The other extents
and face checks are unchanged.

This guard limits conversion. A proof relying on computing precisely
this dependent case may still fail until the evaluator can share
transport fillers. There is no change to the checking budget, the
fixtures or the declaration acceptance criteria.

The guarded build checks Cubes, `Data.Bool.Properties` and
`Data.Nat.Order` at 42, 133 and 189 definitions respectively.
The evaluator, elaboration and interval differential suites pass.
[Measurements](../bench/history/2026_12_13_bounded_universe_transport/README.md)
separate the resource failure from equal-output controls.
