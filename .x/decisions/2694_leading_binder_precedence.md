# 2694. Parse the final operand of leading binder notation

In the coprimality decision procedure, the syntax for a hypothesis
context starts with the bound variable. Its body starts with an
interpretation operator at the same precedence. Agda 2.8.0 identifies
the binding notation as a prefix even though the binder is written
before its first delimiter.

Use the right-hand grammar for notation with a leading binder and
a trailing expression. This is the same grammar used after a prefix.
Keep the precedence and the existing checks on binder positions.
An ordinary leading operand stays subject to its declared associativity.

The oracle and release checker accept the prefix at levels 20 and 30
and reject level 10. The mixfix, operator, notation, elaboration and
metaprogram suites passed. The [two modules](../bench/history/2026_12_19_prelude_coprime/README.md)
check the syntax in context. The rational number proofs still need
normalized domains from reflection.
