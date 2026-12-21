# Share long blocked applications during solution readback

In Equality's Church truncation proof, one blocked application
has ten eliminations. Renaming its arguments into an identity
substitution spent more than 78 million steps in a single attempt.
The same subterms appear many times in the expanded proof tree.

Use the existing full-context solution reader on long stuck
applications in unique inference mode, even when the interval
primitives are absent. Inspect at most eight list cells to select
this path. Short ordinary calls still go through renaming. Keep
the existing exclusions for operand capture and rewriting.

A table belongs to one attempted solution and keys completed terms
by value and binder depth. An out-of-scope variable or occurrence
of the target still exits to the ordinary renamer. In particular,
a hit earlier in the spine cannot establish the final argument.
The regression checks sharing, both failures in the last argument,
the short case and lossy inference in all four evaluators.

The release checker now completes all 971 definitions of
`H-level/Truncation/Church.agda` under the same limits. This does
not establish that the other quotient constructions check.

See the [control measurements](../bench/history/2026_12_21_blocked_solution_readback/README.md).
