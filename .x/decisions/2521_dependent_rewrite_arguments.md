# Transport dependent arguments across successive local rewrites

The dependent pair in MLTT.Completeness.Pi supplies two proofs to
the same call after two rewrites. The second proof's type mentions the
rigid variable represented by the first pattern alias. Moving only the
first argument loses that dependency.

Use the existing enclosing-argument walk on the application after each
rewrite. A callee's implicit prefix remains off limits. Resolve a plain
alias to its bound parent slot, deduplicate by slot and transport each
affected argument. The dependency sort and kernel check still validate
the generated telescope. Projections and applied variables cannot stand
in for a bare parent slot.

Agda 2.8.0 with double checking and the release build accept the pair
example and reject its successor-index variant. Abstraction, auxiliary
and elaboration tests passed, including the sibling capture rejection.
The pinned MLTT.Completeness.Pi now checks all 368 definitions.
Mint.Completeness.Nat still needs work beyond this case.

See the [control measurements](../bench/history/2026_12_18_dependent_rewrite_arguments/README.md).
