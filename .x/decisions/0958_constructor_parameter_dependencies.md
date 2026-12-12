# Solve dependencies from constructor targets before generalizing

In `Reflection.AnnotatedAST`, the parameter of `Termₐ′` fixes the
level of the generalized annotation `Ann`. Turning that level into an
independent constructor field made the constructor appear to change
the datatype parameter. Agda 2.8.0 checks the target
[inside generalization](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/Rules/Data.hs#L359-L375).

Supply the datatype identity to the constructor signature check. When
the variable types created additional metavariables, walk the telescope
under fresh rigid fields before freezing those metavariables. For the
declared datatype only, try to equate a parameter argument with its
original slot if that argument is a dependency created in this signature.
Exclude variables named directly in the signature, following solved
aliases so that a written parameter cannot be silently specialized.
Leave indices alone. A failed trial does not commit a solution. The
existing post-generalization checks still validate the complete target,
the field sorts and outstanding obligations.

The generalization tests cover a type family behind an alias and a
term indexed by a natural. The pinned Agda checker agrees on both.
It also rejects the explicit conflicting level, the successor of the
declared level, a written natural replacing a parameter and the wrong
index at a constructor use. The safe `ConstructorTarget` example
constructs and eliminates the resulting type and proves a round trip.
Agda double-checked it and all agx modes checked the specification.

This rule handles exposed datatype applications and direct flexible
arguments. It does not infer a missing result family or descend into
arbitrary expressions to identify a dependency.

[Package results and timings](../bench/history/2026_12_13_constructor_parameter_dependencies/README.md)
