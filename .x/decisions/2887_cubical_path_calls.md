# 2887. Share costly calls when comparing structure paths

The composition law in Algebra.Univalence repeatedly constructs a
structure path through nested equivalences. A trace of one application
of `uaAlgebra` alone reached 17 million steps. Quoting the entire
system to restrict a wall then copied the equivalences again.

Use the [declaration table](2331_retained_calls.md) in Cubical sessions
with unique inference and call retention. Index unique calls down from
`max_int`, separate from the low global ids used by lossy inference.
Keep the existing exact input, depth, rollback and lifetime checks.
Only nonempty applications costing at least 1,024 steps are stored.
For a lambda, applied definition or nonempty constructor, retain the
supplied spine up to 24 arguments so a free variable bound can use it.
Operand capture, active rewriting, line reading and termination with
retention disabled keep the ordinary path.

Try direct restriction of a single wall as soon as a current table
exists. A closed call with unchanged inputs needs no substitution.
Replay changed inputs, including those of a partially applied function
like `doubleComp-faces` and the enclosing homogeneous composition.
The ordinary readback remains available if the bounded walk fails.
Test both endpoints against full readback, and check mode separation,
changed inputs and withholding across all four evaluators.

The [clause scan](2886_clause_spines.md) is also needed for the final
termination check. Can an expensive projected equivalence avoid building
its unused fields altogether? See the
[measurements](../bench/history/2026_12_20_cubical_algebra_univalence/README.md).
