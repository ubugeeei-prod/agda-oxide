# Compare partial definitions with lambda arguments during abstraction

Mint's offset law compares a partially applied environment conversion
with the lambda that looks up the first component at a shifted index.
Structural eta contraction cannot remove the shift under the projection.

In the existing comparison of arguments with matching application
prefixes, allow one relevant lambda opposite a definition with an
unconsumed binder. Compare both at the same fresh variable. Retain the
guards against shifted contexts, placeholders and unsolved metas.
The reduced example agrees with Agda 2.8.0 with double checking for
one shift and rejects a second shift. Mint Semantics/Properties/Domain
and Unbox SemanticProps now check 90 and 109 definitions respectively.

See the [control measurements](../bench/history/2026_12_18_partial_lambda_arguments/README.md).
