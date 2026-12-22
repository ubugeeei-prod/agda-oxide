# Keep the module arguments of a synonym's constructors

A pattern synonym can name a constructor that a module application
copied, as in `open Tree Op arity public` followed by
`pattern inj M = node a M`. Used as a term where the datatype's
parameters are unknown, `inj M ≡ inj N` left those parameters unsolved.
Agda 2.8.0 accepts it, and ag2o accepted the expanded constructor.

The fixed parameters of a copied constructor are stored by source token.
A synonym used as a term is checked at the token of its use, which had
no entry. Store the copies in the synonym when it is declared and
install them at that token.

Store only copies that take no arguments from the declaring context.
If one synonym, or an overloaded group, names two different copies of
the same constructor, leave its parameters to inference. A synonym whose
body uses another synonym does not inherit its copies yet. Both cases
can only reject. Patterns keep their previous checks.

This checks `rewriting/examples/CastDeterministic` in
abstract_binding_trees.
