# Compare dependent fields after splitting a natural index

Keep the parsed projection in a clause head. Rebuilding an identifier
from its first token loses the field in a qualified name such as
`Iso.fun`. When a definition combines ordinary and projected branches,
use the original span for resolution and retain the field identity
and shadowing checks.

A projected path can split on a natural argument **before** its
interval. Replay a direct split only for a relevant, bound natural
in that prefix. Specialize the context and refresh the field, target
and function type for zero and successor of a fresh natural. Reuse
the missing-clause refutation to establish when the function has no
possible input, as for Fin zero. Compare the full functions otherwise.
The regression checks a successor branch with a wrong endpoint.

The [neutral path rule](1027_projected_paths.md) also applies at the
complement of a rigid interval variable. Reversal preserves this
variable. Keep the same blocker and neutrality tests and do not
generalize to arbitrary interval expressions. This is enough to infer
the constructor under congruence on the reversed abstract group law.

[Results](../bench/history/2026_12_13_finite_indices/README.md)
separate successful checks from budget exhaustion.
