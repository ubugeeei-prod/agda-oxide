# Bind the arguments of dotted constructor heads

HoTT-Intro/Agda uses `{.succ-ℕ x} (pair x refl)` in
`book/06-universes.agda`. Agda 2.8.0's `applyAPattern` in
`Agda.Syntax.Translation.ConcreteToAbstract` translates an applied
dotted constructor to a lazy constructor pattern. Its arguments are
patterns. In contrast, the ordinary dot pattern `{.(succ-ℕ x)}`
refers to a variable bound elsewhere.

Resolve the head as a constructor, keeping its overloads and fixed
parameters. Preserve a distinct pattern until a later split determines
the constructor. When the slot is canonical, decompose its fields
through the same alignment and name checks as other constructors.
A neutral slot cannot supply its own evidence by case analysis.
Defer it while other patterns can refine the slot. The exception for
eta records follows `Agda.TypeChecking.Rules.LHS`, where projection
determines all fields. Dotted heads in pattern synonyms are still
unsupported.

In a multiple-clause function, splitting on `pack zero` in the first
clause can make the index a successor in the second, even if the second
clause uses a wildcard for the witness. A first implementation accepted
that invalid clause. Check each affected row on its own before coverage.
Use a private copy of its usage marker and stop at a leaf before handling
declarations or checking the body. Ordinary compilation still checks
the complete clause and produces the only retained tree.

The [tests](../../agda-oxide/semantics/elab/clauses/patterns_test.ml) distinguish
the invalid wildcard from a valid `pack _`. In 21 standalone examples
Agda with double checking and four Ag2O evaluators agreed on eight
acceptances and thirteen rejections. These include repeated variables,
record eta, arity errors, inaccessible expressions and impossible heads.
The [Agda example](../../agda-oxide/semantics/elab/clauses/patterns.agda) proves
computation and recovery for a successor determined by equality.
It does not establish completeness of split selection.

[Package replay and measurements](../bench/history/2026_12_14_forced_heads/README.md)
