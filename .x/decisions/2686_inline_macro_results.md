# Distinguish ordinary data from inline record results of a macro

A reflected instance method can leave a solved metavariable at the
head of a clause. In Cubical Mini's show derivation this happens for
a constructor name, and again for a method producing a lambda.
An unrelated non-eta record with an inline constructor in the same
environment made the conservative translation check reject both.

For a solved alias or a lambda projecting a solved receiver, inspect
the result at fresh rigid variables. Limit the head walk and the
number of opened binders to 32. Only a constructor of a non-record
datatype passes this additional test. Keep the original solution
and all the existing translation checks for marked record results.

Agda 2.8.0 and the release checker reduce the method in the regression
case to the requested color. The opposite color fails. Replacing the
color by a non-eta record with an inline constructor cannot justify
the claimed equality. Agda rejects the equality and the release checker
still refuses that translation. The original derivation now advances
to an overloaded pattern synonym at line 139. It is not counted here.

[Release control](../bench/history/2026_12_19_inline_macro_results/README.md)
