# Compare partial arguments during rewrite abstraction

The two sides of the second rewrite in Substitution.rename-id use
different partial definitions for the identity substitution. Agda
normalises the with telescope before abstraction. Our readback can
retain different heads until the last argument arrives.

When the application prefixes agree, try a read-only comparison of
the arguments applied to the same fresh variable. Require both
definitions to have a remaining plain binder. Do not cross shifted
contexts or evaluate placeholders or unsolved metas. Charge for
the walk and the identity environment. This is a restricted case of
normalisation under a binder, not general higher-order matching.

The pinned checker and Agda 2.8.0 with double checking both accept
the wrapped zero shift and reject the successor shift. Substitution
and Fold2 check in all four evaluation modes.

See the [control measurements](../bench/history/2026_12_18_partial_rewrite_arguments/README.md).
