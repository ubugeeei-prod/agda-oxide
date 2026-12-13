# Abstract a point before a path argument

In Bouquet.Discrete, function extensionality introduces the interval
coordinate before the function argument. An equation of the form
`?p Γ x @ i = q x @ i` can therefore have the newest variable x and
the preceding variable i in the opposite order to their applications.

Try the permutation only when the other path is a rigidly blocked
call at that same point. Require the remaining arguments to precede
both variables. Use the ordinary scope and occurrence checks, check
both endpoints and replay the original equation read-only before
committing. Failed trials restore the previous solutions.

The Agda interval model proves that swapping the two slots preserves
evaluation and face comparison. The source tests also reject the
wrong left endpoint, the wrong right endpoint and a capture outside
the permitted context. Agda 2.8.0 agrees on these three negatives.
General permutations remain open.

[Workload and measurements](../bench/history/2026_12_13_bouquet/README.md)
