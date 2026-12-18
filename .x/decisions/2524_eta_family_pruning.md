# Recognize eta-expanded neutral families during pruning

Substitution can leave a hole applied to an expanded family such as
`λ x y → F i x y`. An argument headed by the same neutral family in
partial form was already eligible for pruning. Match only the exact
sequence of fresh variables in reverse spine order. Require the
retained arguments to be older bare variables. Reapply a blocked head
to verify that the prefix alone is still rigidly blocked. Preserve the
normal rigidity checks on the result. Other lambdas stay untouched.

Agda 2.8.0 with double checking and the release checker accepted
two reduced substitution examples, one with postulates and one with
functions blocked on a natural number. The regression covers a valid
eta expansion, a reversed application and a repeated fresh variable.
Core, unification, head order, operand and elaboration tests passed.
A motive whose function takes hidden parameters also needs the
equality proof to determine its domain.

See the [control measurements](../bench/history/2026_12_18_eta_family_pruning/README.md).
