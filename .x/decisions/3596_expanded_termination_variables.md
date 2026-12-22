# Compare a variable with the pair of its projections

`last (x ∷ (y ∷ ys)) = last ((fst y , snd y) ∷ ys)` failed the termination
check although Agda 2.8.0 accepts it. The same shape arises when inference
solves a hidden argument with an expanded record. Since `6b3bc72bd` this
happened in Cubical's `Group/Free` at line 140, which stopped seven recorded
files.

The subterm comparison now treats a value of an eta record as the variable
`x` when each field is the matching projection of `x`, at any nesting. The
two are equal by eta, so no call gains a decrease that it lacked. Swapped
projections and a call on the whole pattern are still rejected, as in Agda.
