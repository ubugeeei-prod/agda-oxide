# Retain deferred calls and projections under identity

Keep the scope and work limits of the [sparse trial](3783_wide_pattern_calls.md)
and restrict the identity case to two images. A deferred computation
must belong to the same callee and physical argument list. A rigid
projection can stand for a long chain through a record. For other
ready images keep the old reduction order. The [broader trial](3792_identity_call_trial.md)
repeatedly increased the cost of Function-universe.

In SolutionSet the local abbreviation W.X has nine arguments and
reduces to a chain ending in a projection. Keeping only pending
images still exhausted the budget at 97:9 in a diagnostic build.
Keeping both shapes let the same root finish. An application of a
projected function need not benefit from that treatment. In
Function-universe many such applications are ordinary equalities.

Use direct level lookup for the full context. A single node counter
follows the trial through binders and nested calls. If copying fails,
fall back to the original read with the work charged. The earlier
identity path unfolded the deferred test. The updated suite checks
argument order, both width limits, scope, self reference, endpoint
reads and a projected field, and distinguishes a ready variable
from a deferred call.

Only the root is established by the SolutionSet replay. Does an
importer preserve the same representation when checking its own
definitions?

See the [control measurements](../bench/history/2026_12_23_identity_projected_calls/README.md).
