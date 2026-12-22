# Retain operands of relations projected from module parameters

A relation can be a field of a record bound by the enclosing
module. Reducing a checked application of that field keeps the
arguments following the record. Their normal forms cannot recover
the distinction between an application of addition and a literal.

For a direct module clause, require the initial unresolved hole at
the root of its single right hand side. Check conversion to the
instantiated signature. On both inference and reduction require
the original receiver variable, the same projection and the same
number of trailing operands. Skip rewriting and speculative contexts.

Agda 2.8.0 with double checking and all four release modes distinguish
`1 + 2` from `3` before and after reduction. The reduced distinction
also holds for a parameterised record. A proof with a different right
endpoint fails type checking. Previously all seven cases stopped on
withheld syntax.

The pinned Propositional check still reports 236 definitions. The
parametrised suite still stops at 52:13. Can the field be recovered
when several applied modules reexport the name? No file is credited.

See the [control measurements](../bench/history/2026_12_23_projected_relation_arguments/README.md).
