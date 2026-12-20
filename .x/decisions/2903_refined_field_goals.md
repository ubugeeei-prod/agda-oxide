# 2903. Recover hidden field indices after a split

A copattern can refine an implicit field index after a split in the
enclosing function. The aliases introduced by the two splits do not
extend the parent's telescope. For a restricted reflection query at the
clause goal, instantiate the original signature with its checked parent
arguments. Apply only the exposed implicit slots to the field and keep
the original module variables on references to earlier projections.

Retain the direct variable path. Require an exact parent arity, the
original goal and the existing conversion check for the refined path.
The paired reflection case checks both the constructor and the earlier
projection. Agda 2.8.0 with double checking accepts the positive case
and rejects the wrong constructor.

What prevents the inverse application in the ordinal construction from
inferring its modality? See the
[measurements](../bench/history/2026_12_20_refined_field_goals/README.md).
