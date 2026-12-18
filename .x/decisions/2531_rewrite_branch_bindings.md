# Keep rewritten proofs in nested with clauses

After an enclosing proof changes type through rewriting, a subsequent
with-expression sees the new slot but its child clause could look up
the old proof. Inherit the transported name at the refined slot just
as for an equation name. The branch's own pattern can still shadow it.

Agda 2.8.0 with double checking and the release checker agree on the
nested rewrite and reject using a newly bound natural as the proof.
The previous release build failed the valid branch. Abstraction,
auxiliary, elaboration and differential tests passed. The original
Mint.Completeness.Nat checks 563 definitions. In concurrent control
runs user time rose 4.3% while mean instruction counts changed by
less than 0.1%.

See the [control measurements](../bench/history/2026_12_18_rewrite_branch_bindings/README.md).
