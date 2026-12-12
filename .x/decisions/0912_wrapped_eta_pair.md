# Reconstruct an eta pair under a unary constructor

At `6ce70052`, the two arguments `fst r` and `snd r` let the pattern
inverse refer to the projections but leave the whole `r` out of scope.
This blocks `?F (fst r) (snd r) = wrap r` in the motive inference
case from Cubical's SetTruncation.Properties.

After ordinary solving, recognize a unary constructor applied to
the same variable observed by both arguments. Require the exact two
projections of one defined eta record with relevant fields. Expand
the variable to its constructor under the wrapper in declaration
order. Keep the original argument order for pattern inversion so
both permutations work and a duplicate earlier argument still blocks
assignment. Retain ordinary scope, freezing and retry checks.

The safe `WrappedPair` examples in `unify.agda` infer both orders
and check their results on distinct natural numbers. Agda 2.8.0
with double checking and all four agx evaluators agree on these
examples and reject an omitted field, a doubled first projection,
a record without eta and an incorrect result. Native tests additionally
cover a repeated projection in the prefix, observations of distinct
variables, an irrelevant field and a frozen metavariable.

This addresses the equation once generated. The full Cubical root
also needs the separate expression inference change. See the
[paired checks](../bench/history/2026_12_13_wrapped_eta_pair/README.md).
