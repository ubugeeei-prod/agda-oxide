# Preserve completed inspections under a larger allowance

A shallow deferred application in the pinned
`Categories.Diagram.End.Parameterized` compares its arguments in 131,545
steps in a development trace. Before changing how much work an optional
inspection may spend, check what extra allowance can change.

In the [spine specification](../../agda-oxide/semantics/core/unify/unify_spines.agda),
`SpineReplay.extend` preserves the answer of every completed walk and
returns the entire extra allowance unspent. The condition and the chosen
branch share one allowance. The result covers both answers. A retry gives
no evidence, and even a completed negative inspection still needs the
ordinary comparison of the images.

Agda 2.8.0 checked the safe specification with `--double-check`. Ag2O
also checked all 147 definitions in safe reference mode. The proof models
the branching walk, not the cost of evaluating a node in the runtime.
Which deferred calls can justify more work before forcing their images?
