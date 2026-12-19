# Preserve rewritten fields across an intervening split

In Mint.Soundness.Pi a single rewrite is followed by a with-expression.
A later where-helper splits again. Its lifted telescope needs the intact
record argument as well as the rewritten proofs. Rebuilding a constructor
inside that record paired its old index with a new proof.

Extend the [record argument rule](2540_rewrite_record_arguments.md)
to this case. Retain anonymous records and the unexposed constructor
arguments beneath them. Keep the field bindings available to the children.
An ellipsis copies the original pattern tokens, so a retained pattern
preceding the rewrite has already been checked. Matching it a second time
reintroduced the old proof type and incorrectly accepted the negative Pack
example. Reject a newly written pattern for that slot until it can be
checked against the transported fields. Keep the generated type check.

Agda 2.8.0 and the checker agree on both nested record and constructor
examples and reject the original proof types. Applying retention to all
rewrites broke Mint.Completeness.Nat. Chains with intervening splits
remain open. See [the package replay](../bench/history/2026_12_19_intervening_split/README.md).
