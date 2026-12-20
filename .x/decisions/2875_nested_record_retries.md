# 2875. Bound retries under constructors and function fields

The proof field of a record may hide a lambda under another constructor
or in a partial function application. The search for pending metas can
still unfold the entire proof. In particular the Zariski lattice stores
a structure in a pair and the homomorphism stores a partial function.

Extend the bounded retry search from [2872](2872_record_retries.md)
to a nonempty constructor field or a retained call whose image has a
function head. Inspect only the original sixteen raw fields. A timeout
in the 1,024-node search keeps the parent for another pass. No change
to field adoption, conversion, erasure or the final check of open goals
is required. Keep the exact search for ordinary datatype heads.
The open question is how to schedule the two operator sections that
are now reached during settlement. See the
[measurements](../bench/history/2026_12_20_nested_record_retries/README.md).
