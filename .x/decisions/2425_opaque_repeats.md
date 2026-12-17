# Compare a repeated variable at a bare postulated carrier

A repeated variable in a rewrite pattern may have a closed, postulated
type without record or function eta. When that postulate has no arguments
or rules and its type is a Set sort, use the first-order comparison for
rigid heads. Retain the carrier identity and recheck the rule table at
match time. A later rewrite can expose a type with eta.

Agda 2.8.0 with --double-check uses the fallback rule for a variable and
a distinct constant and for two distinct postulates. The previous native
test documented the latter gap. Check the accepted fallback and reject
the wrong diagonal result. Keep undecided record comparisons unchanged.

Calf.Data.IsBounded advances from line 27 to line 50, where the continuation
is a constant lambda. This change adds no module to the count. See the
[control runs](../bench/history/2026_12_18_opaque_repeats/README.md).
