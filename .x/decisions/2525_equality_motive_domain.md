# Learn the motive domain from the equality proof

In `subst (λ f → f _ _ r) eq p`, checking f as a function of three
explicit arguments can miss its two leading hidden parameters. Wait for
the proof when the lambda applies its own binder of unknown domain and
the next two plain hidden endpoints are the arguments of the builtin
equality. Keep macros, tactics and erased binders on their usual paths.

Use a typed placeholder for the family. Insert the omitted endpoints,
check the equality, then check the lambda and constrain its placeholder.
Apply the family, endpoints and proof in source order. The existing
[pruning rule](2524_eta_family_pruning.md) then handles the expanded
function argument. The independent path test moved without changes.

Agda 2.8.0 with double checking and the release checker agree on the
valid example and on rejection of a witness of the wrong relation.
Head order, operand, application, elaboration and differential tests
passed. Both MLTT and Mint check Soundness.Properties.LogRel.

See the [control measurements](../bench/history/2026_12_18_equality_motive_domain/README.md).
