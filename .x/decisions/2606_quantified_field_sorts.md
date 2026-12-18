# Settle equations before closing a level binder

A field quantified over v and w can have an inferred universe
`lsuc v ⊔ ?u v w`. The result of the inner quantifier already
constrains ?u, but the equations are still pending. Moving the join
outside the binder for w would lose a real dependency. Reversing the
order of the levels made the existing rigid summand check succeed.

When a level binder closes over an open result sort and equations
remain, run the ordinary deferred settlement before computing the
function sort. Preserve the existing checks for unresolved constraints.
Agda 2.8.0 and the checker accept both orders in the reduced record
and reject the wrong vector index. Retrying instance goals alone
did not help because all the witnesses had already been selected.

[Release measurements](../bench/history/2026_12_19_quantified_field_sorts/README.md)
include the two vector interfaces and the ergonomic representation.
Data.Vec.Base still needs an instance for the successor branch.
