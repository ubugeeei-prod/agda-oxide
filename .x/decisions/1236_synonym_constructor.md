# Let a dependent application choose a pattern synonym's constructor

In graded-type-theory, `pattern _⁰ φ = false ∷ φ` uses a constructor
name shared by lists and vectors. In `PE.cong _⁰ p`, the type of the
whole application determines which constructor to use. Expanding the
synonym first creates a lambda and checked operands with callbacks.
Constructor postponement cannot safely retain those callbacks.

Keep the bare synonym as a written operand in the existing application
plan. Use its typed placeholder in dependent result types. After those
comparisons the ordinary operand check expands the synonym and equates
the checked term with the placeholder. No callback or extra session
state survives the application. An ambiguous expansion still fails if
the result leaves the owner unknown.

Use the entity already looked up for the operand, respecting local
shadowing. The extra case requires a function domain, an explicit,
relevant, non-erased parameter and an unnamed argument without syntax
binders or a checker. Parentheses preserve the test. An applied head
does not qualify. Lambda construction, binder levels, relevance and
instance search remain with their existing checkers.

[Measured controls and differential cases](../bench/history/2026_12_14_synonym_constructor/README.md)
cover this choice. The broader case where an applied synonym must first
supply the type of an equality endpoint remains open.
