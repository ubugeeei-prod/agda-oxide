# Resolve a syntax binder that shadows an operator part

Cubes.Subtypes in Cubical v0.9 imports the prefix operator `∂_`.
At line 49 the token `∂` in a nested dependent pair is a binder.
Treating it as a prefix makes the next delimiter look like a missing
operand. Renaming the binder and its use in a temporary copy let both
Agda 2.8.0 and agx check the file.

Keep ordinary parsing first. On an expression parse failure, try one
additional parse treating the unqualified operator part immediately
before the failure as an atom. Accept this reading only when the very
same token is a leaf in a binder slot of a resolved syntax declaration.
Use the existing notation lookup for qualified and unqualified names.
Charge the traversal to the checker and retain the usual ambiguity
checks. If the retry fails, preserve the original diagnostic. Multiple
simultaneous binder conflicts may still require disambiguation.

The reduced example checks equality with an outer variable and
computes with the original prefix operator after leaving the body.
Agda 2.8.0 with double checking and agx reject a changed index, the
operator part in an ordinary argument slot, and its use alone in
the binder's domain. The [safe example](../../agda-oxide/semantics/elab/notations/notations.agda)
checks restoration by reflexivity.

The unmodified Cubes.Subtypes now passes with 24 definitions. Cubes
and Cubes.HLevels reach HLevels:126, where an inferred result cannot
take another argument. Agda 2.8.0 accepts all three modules. See the
[control](../bench/history/2026_12_12_syntax_shadowing/README.md).
