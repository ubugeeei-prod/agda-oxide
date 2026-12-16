# Infer result types through deeper binary eta pairs

TypeTopology's `Field/Axioms.lagda` binds a named ordered field, leaves
the result type of `addition-commutative` open, then splits the argument
into a tree of pairs. The component returned at the right-hand side has
a type that refers to earlier components. The [two-level inverse](1230_nested_pair.md)
could not express those components as projections of the named parameter.

Keep the existing eta, relevance and saturation checks. In the
[borrowed inverse](../../agda-oxide/semantics/core/rename/rename_inverse.ml),
a nested pair can contain another application of the same defined binary
constructor. Require a fresh bare variable at every leaf of that subtree.
Visit the second field first, as in the stored operands. A duplicate or
a variable with an earlier projected key stops inversion. Only inspect
deeper pairs when operand capture and rewriting are inactive. A declined
inverse leaves the equation available to the existing solver.

Number direct projections 0 and 1, and children of path p by
`2 + 2 * p + side`. Give output positions a 17-bit field slot, independent
of the 4,096-entry range used for input projection keys. At depth d
the first code is `2^d - 2`. Stop extending a path at depth 16 and
permit at most 64 nested pair nodes under each outer field. Both limits
matter because each leaf searches the inverse already built. Charge a
step at each visited pair, including on a later failed match. Exhausting
the step budget still propagates a resource error. [Readback](../../agda-oxide/semantics/core/rename/rename.ml)
recovers the parent before selecting each field from the original
constructor's projection table.

The [Agda example](../../agda-oxide/semantics/core/rename/rename_inverse.agda)
infers a dependent function type and proves that the result computes
to the third successive second projection. In the reduced example
ending at `check = read`, changing the argument to anonymous `T → _`
makes the required variables unavailable. Replacing the codomain with
`fst p` selects the wrong projection. Agda 2.8.0 and all four Ag2O
evaluators reject both changes. The reduced example itself checks in
310 steps and runs out at 309. Inversion across distinct record
constructors remains open.

The [native tests](../../agda-oxide/semantics/core/rename/rename_inverse_test.ml)
cover the depth and breadth boundaries, earlier arguments, capture,
rewriting, relevant fields and resource exhaustion. The
[unification cases](../../agda-oxide/semantics/core/unify/unify_spines_test.ml)
now solve all four leaves of the formerly blocked three-level pattern
and retain negative checks on frozen metas and repeated leaves. All
500 core cases pass on OxCaml 5.4.0+ox. See the [pinned package check,
allocation probes and process measurements](../bench/history/2026_12_16_nested_pair_fields/README.md).
