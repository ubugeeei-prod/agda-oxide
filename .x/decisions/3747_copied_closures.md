# Accept a copied lambda over the same captures

After decision 3728, `left-fst≡right-fst` in `ZCohomology.RingStructure.RingLaws`
of Cubical f92da774 still spent 93.4 million of its 99 million steps on one
comparison: the proof that the pointed maps of a cup product have the right
h-level, against itself. The two lambdas had physically equal captures and
equal syntax. They were separate objects because the proof had been read back
twice. The shortcut for copied syntax only ran under unique inference, so
lossy sessions opened the lambdas and compared their normal forms.

Accept two lambdas in a lossy cubical session when every captured value is
the same object and the bodies have the same syntax. This solves nothing and
needs no evaluation. `Copy` and `closure` in `unify_bodies.agda` already state
the rule.

The syntax of that proof has 54,852,484 nodes when counted as a tree. The
comparison shares repeated pairs and takes 7,231,783 steps. Limits of 4,096
and 262,144 steps stopped inside it and left the file failing at the same
place, so allow 16,777,216. A failed attempt delays the next one by at least
as many steps as it used, so attempts at most double the work.

RingLaws now passes line 142 and exhausts its budget at 155:8, where
`→∙Homogeneous≡` meets itself with an unsolved argument.
