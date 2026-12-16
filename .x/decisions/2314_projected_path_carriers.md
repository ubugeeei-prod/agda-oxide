# Resolve projected carriers before comparing path endpoints

Cubical.Algebra.CommRing.Instances.Unit proves that any two maps to
the unit ring agree. In the reduced example the target object is
implicit. Its first projection occurs in the expected type of a path.
The outer comparison postpones an equation on that projection.
Expanding the object later makes its carrier a fresh metavariable,
but comparing the endpoints immediately misses the singleton record.

After a successful expansion, retry pending equations when the expected
type forces to the builtin path. This reuses the ordinary retry logic
and preserves failures. The ordinary typed endpoint comparison still
has to establish equality. Do not assume that a projected carrier or
a record with one field is a singleton.

The regression failed on ef33c15f8. The standalone version with builtin
imports checks in Agda 2.8.0 and all four evaluators in 789 steps and
reports resource exhaustion with 788. Replacing the target by Bool or
disabling record eta rejects the proof in both checkers. A second
reduction using Cubical's own funExt and Lift also checks.
[Measurements](../bench/history/2026_12_16_projected_path_carriers/README.md)
include the user time increases on the named instance control.
