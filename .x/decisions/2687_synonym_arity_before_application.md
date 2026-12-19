# Select an overloaded constructor by synonym arity

In Cubical Mini's show derivation `var₀` supplies the variable index
and an empty list of eliminations. Only the term constructor accepts
both fields. The enclosing composition has not yet supplied a function
type when the synonym needs its missing argument.

Use the existing constructor argument check on the expansion before
refining a flexible expected type to a function. Require a unique
candidate, then check each missing parameter and the result as usual.
If several candidates remain, a flexible type gives no new permission
to pick one. Existing delays at known function types are unchanged.

Agda 2.8.0 and the release checker accept a parenthesized identity
application to a partially supplied synonym. Both reject the wrong
result datatype and two constructors accepting both fields. The
synonym, synonym term, expression and elaboration suites passed.
The pinned derivation proceeds to a query on an undeclared name.
[Release control](../bench/history/2026_12_19_synonym_arity/README.md)
