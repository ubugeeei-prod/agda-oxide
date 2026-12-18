# Apply public rules after receiving a function argument

A withheld definition can reach its rule arity after it is passed
through a higher-order call. Application used to append the new
argument to the blocked value without trying its public rules.

Retry rewrite matching only for a head waiting for its own definition,
with active rules and an application-only spine. Charge the inspection
and preserve the original blocker on a miss. This never opens the body.

Agda 2.8.0 with double checking and the updated evaluator reduce the
successor case through a higher-order call. The zero case still fails
both directly and through that call. The pinned rewriting/AbstractBindingTree
module passes line 124 and stops at the next rule on line 125.

See the [control measurements](../bench/history/2026_12_18_resumed_abstract_rewrites/README.md).
