# Keep family calls in inferred types

`Algebra.CommAlgebra.AsModule.Properties` of Cubical f92da774 defines
`χ₂ = contrHom y x .fst` without a signature and composes it with the
algebras omitted. The inferred type was stored unfolded in every cubical
session. `CommAlgebraHom M N` unfolds to a pair whose second component
mentions `CommAlgebraStr→AlgebraStr M`, which rebuilds the structure without
its commutativity proof. Comparing the unfolding therefore cannot determine
`M`, and line 295 reported an unsolved argument. Writing the expression in
place of its name, or giving the signature, already worked.

Under lossy unification, close the inferred type with the signature
readback, which keeps the calls of families as Agda does. If the type is a
solved metavariable, open that solution first. Line and endpoint readback and
unique inference keep the unfolded form.

The tests cover a definition, a local binding and a type obtained from an
implicit argument, and refuse a different algebra. The original module checks
with its 295 definitions; 13 more modules import it. Should unique inference
in cubical sessions keep these calls too?
