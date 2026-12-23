# Take omitted records from the target before checking their proof

`CommRingHom≡ $ p` proves `f ≡ g` from `p : f .fst ≡ g .fst`, with both
homomorphisms omitted. Checking `p` first split them into fields. Comparing
the result with the target then evaluated the proof field of a transported
homomorphism, for 47 to 56 million steps in `CommAlgebra.Univalence` of
Cubical f92da774.

When the result of such an application is a path between two unsolved
records with eta, compare it with the target before checking the operand.
The comparison uses a fresh argument that no metavariable has in scope, so
a success holds for every argument and is not repeated afterwards. If it
fails, undo it and check the operand first, as before.

Assign the two endpoints in the original context. Assigning them under the
fresh argument read the target's fields back in full: a test with a large
field took 18,715 steps instead of 2,273.

Applying the rule to every open result type broke
`Categories.Displayed.Section.Base` at 241:54, where the operand is needed
to infer the endpoints. The restriction to unsolved records avoids that.

All 1,070 recorded Cubical files still pass. No small example reproduced the
cost itself. The test instead checks the reported mismatch, which now names
the endpoint the target asks for, and bounds the steps of the large field.
