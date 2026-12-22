# Exercise diagonal inference through the source checker

The [intersection rule](3644_diagonal_intersection.md) leaves the
restricted family open. A source test supplies its value in a second
proof and checks the result away from the diagonal. For a function
independent of the first argument with `f x x ≡ suc x`, the result of
`f 0 1` must be 2. Both orientations of the first equation work.

On the forward example, release dcbdb06b3 reported an unsolved
metavariable in all four modes. Release 5b7bcdc7f and Agda 2.8.0
with double checking accept both orientations. They reject the
answer 1, a function that uses the wrong slot and the example
without the second proof. The incremental workspace check ran
211 tests. Does the same problem arise with a dependent second
input? This example uses two independent natural numbers.
