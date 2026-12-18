# Transport enclosing evidence into a local with branch

MLTT and NonCumulative prove transitivity with a local helper. Matching
the returned records changes the types of two proofs supplied to a
nested call. Both proofs come from enclosing pair patterns. Transporting
just one leaves the other proof at the original projected index.

For a single ordinary branch without a local block, collect referenced
arguments of named calls and direct returns. Preserve the implicit
prefix of each enclosing callee. Add a helper parameter for each
distinct referenced slot whose type changes, including pattern aliases.
Leave dependencies of the scrutinees in place. The generated telescope
must still typecheck, and rewrite selection retains its single-proof rule.

The nested call agrees with Agda 2.8.0 with double checking on the valid
pair and a wrong index. The pinned Semantics/Properties/PER modules now
check 337 definitions in MLTT and 371 in NonCumulative/Ascribed.

See the [control measurements](../bench/history/2026_12_18_with_enclosing_evidence/README.md).
