# Resolve overloaded constructors before rewrite abstraction

An overloaded constructor under an instance projection can leave a constructor
obligation after the equation itself settles. In Mint's `O-resp-≈` the operand
`v 0` in `v 0 [ σ ]` remained hidden behind a metavariable at abstraction time.

Retry the same pending work as for a with-expression before computing rewrite
occurrences. The declaration still has to discharge unresolved obligations.
The reduced projection example now agrees with Agda 2.8.0 with double checking
on both a matching argument and a mismatched index. The pinned Mint
`Statics/Properties/Ops.agda` checks all 105 definitions.

See the [control measurements](../bench/history/2026_12_18_rewrite_overloads/README.md).
