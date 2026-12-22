# Drop unused inputs of a pair when that leaves a pattern

Rechecking the 1,056 recorded Cubical files on one build found 26 that no
longer pass. `DistLatticeSheaf/Extension` stopped at `98a5e7310`, which
[retains the calls in a pair](2906_pruned_pair_fields.md) when pruning.
A retained family call mentions inputs that its value discards. In lossy
inference `(F x (h y) , x) ≡ ?g x (h y)` then kept `h y` although `F` drops
its second argument, and never became a pattern.

Read the retained calls first, as before. When the application they leave
is not a pattern, also read the expanded pair, and prune with that support
if it does leave a pattern. The equation then solves at once. Otherwise
keep the wider support, so the Agda Unimath case behind decision 2906 still
waits for its later equation.

Do this in lossy inference only. Unique inference relies on the retained
reading to avoid copying large proofs, and a test bounds that work.

`Extension` and `ComparisonLemma` check again. The test prunes the equation
above, and keeps `h y` when the second field uses it.
