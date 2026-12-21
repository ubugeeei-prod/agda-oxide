# 3201. Refine the middle field of a left nested pair

In a pair of the form `((a , b) , c)`, matching an equality of
the suffixes fixes b and c from the same earlier parameter. Refine
matching projections only at the same typed eta fields. For a new
typed metavariable retain the independent first component when
the source remains bound and the two copied fields have exactly
that source. Keep existing metavariables and the earlier pair intact.

Can inference recover the original ordinal parameters of a
projected simulation? See the
[measurements](../bench/history/2026_12_21_nested_pair_suffix/README.md).
