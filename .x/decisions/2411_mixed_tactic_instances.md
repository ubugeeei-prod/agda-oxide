# Isolate a tactic's leading instance goals before catchTC

The first `auto` in Tactic.Nat.Subtract.By line 33 introduces two
instance goals. An older goal from the surrounding expression remains
on the queue. The [single-origin pass](2408_reflected_instances.md)
therefore skipped both goals needed to compute the tactic's equality.

Take the contiguous prefix whose token and source match the current
tactic. Run the same nonfinal pass in its original order, outside
the trial, and restore the older tail on every exit. An enclosing
trial still prohibits this pass. Do not alter rollback or the refusal
to commit unresolved term constraints.

A reduced example applies a function whose last argument determines
its instance. Its first argument runs a tactic that needs a separate
instance to reduce a projection. Agda 2.8.0 and Ag2O accept the case
at zero and reject the case at one. The earlier instance supplies a
field used in the result, which is checked by reflexivity. All 84
metaprogramming cases and the reflection differential pass.

The first tactic now checks. The second at line 34 attempts to inspect
a withheld reflection. No new package success is counted here.
See the [ByEq measurements](../bench/history/2026_12_17_mixed_instances/README.md).
