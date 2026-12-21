# Check a pair field against its postponed implicit telescope

In Equality's structure identity principle a pair pattern binds a
proof whose type is an unsolved family applied to the first pair.
A delayed equation already relates this family to an implicit
function type. Inserting lambdas first checked the proof at the
result type and left a constant function where the proof was needed.

For a local operand, look for a pending equation exposing an implicit
binder on that family. Inspect at most 64 equations. This is only a
reason to try unifying the full field type with the expected type.
Keep the term only on successful unification. Keep every original
equation due and retain normal argument insertion on failure.

The source tests check a known family, reject a wrong field, and
require an unconstrained family to stay unsolved. Agda 2.8.0 agreed
on these outcomes. In the pinned file the mismatch at 196:7 gives
way to a distinct projection comparison at 278:108. The file is
not counted.

See the [control measurements](../bench/history/2026_12_21_postponed_pair_telescope/README.md).
