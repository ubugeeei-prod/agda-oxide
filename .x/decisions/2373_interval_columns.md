# Retain a local interval parameter in termination comparisons

In Cubical.Algebra.Polynomials.UnivariateList.Properties, the left line
case of addition passes its coordinate to a local helper. The helper
mentions addition again under a lambda on a fresh right operand. The
right operand is no longer smaller. The left one is the empty point.

Agda 2.8.0 registers INTERVAL as BuiltinData in
Agda.TypeChecking.Rules.Builtin. TermCheck.setMasks therefore keeps a
parameter typed I under --without-K. With `-v term:30` on the first
89 lines, the call to the helper strictly decreases from the line to
its coordinate. On the return edge the nullary point is non-increasing
against that coordinate. The composed cycle has a strict diagonal.

Our representation uses Primitive Interval_type. Keep this type as
a structural target alongside the datatype and size cases. Do not
change the treatment of the synthetic coordinate introduced by path
result expansion, or the masking of refined captures. The rule creates
no new strict comparison itself.

A reduced binary projection failed before the change. Pinned Agda
and all four release evaluators agree on three positive and five
negative variants, including rebuilding the line and passing a
nonempty point. The projection takes 386 steps and fails at 385.
See [measurements](../bench/history/2026_12_17_cubical_interval_columns/README.md).
