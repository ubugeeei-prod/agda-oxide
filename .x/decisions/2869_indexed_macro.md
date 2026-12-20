# 2869. Infer two indices before inspecting a proof goal

At line 149 of Cubical.AlgebraicGeometry.ZariskiLattice.Base,
the proof passed to √FGIdealCharRImpl contains a ring solver. Its
domain is already a function, but its codomain still depends on the
two written holes. The solver needs the expected inclusion to fix
both before it asks for the type of the goal.

Check the two holes through ordinary application. For a final
explicit lambda containing a macro, keep its independent operand
waiting while the result is compared. Inspect up to 64 syntax nodes
through applications and parentheses, and charge each visit.
Keep dependent operands, the proof itself and the result subject to
the usual checks. Reflection still rejects unknown sorts.

The two endpoint tests agree with Agda 2.8.0. The full file now
stops at line 159. How should the first powerset argument to
⊆-trans recover the proof field of its predicate? See the
[measurements](../bench/history/2026_12_20_cubical_indexed_macro/README.md).
