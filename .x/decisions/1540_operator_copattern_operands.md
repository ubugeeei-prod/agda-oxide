# 1540. Read dotted field operands as copatterns in operator heads

PS-Lenses defines a record with `(.poset -Ω₀) .Poset.Carrier`. The
first dotted field fills a hole in the operator `_-Ω₀`. It projects
the result of the definition before the second field is selected.
The existing operator fallback treated its operands as ordinary
patterns, which made the second field project the outer record.

Apply the existing clause-head projection handling to operator
operands when one of them is a dotted field. Keep the order of
patterns before and after each projection. The same projection
lookup and result type checks now apply to both operator notation
and ordinary clause applications.

Agda 2.8.0 accepts the unchanged PS-Lenses definition and the
reduced cases with prefix, postfix, and infix notation. Both
checkers reject a field of a different record and a projection
that precedes an explicit function argument. The
[copattern checks](../../agda-oxide/semantics/elab/clauses/copatterns_test.ml)
also cover a dotted argument that remains a pattern.
