# Check arrow codomains outside their anonymous domains

At Codata.Sized.Colist.Properties line 124, the helper for
`λ where .force → unfold alg a′` captured an inaccessible equality
proof from the preceding arrow. The with-function replaced `alg a`
with `w` in that proof's type. Its extra argument still expected
`alg a ≡ just (a′ , b)`, so kernel checking failed.

Follow Agda 2.8.0's distinction between `A.Fun` and `A.Pi` in
`Agda.TypeChecking.Rules.Term`. Check the arrows in a chain in
the source context. Count preceding arrow binders, then raise the
free indices of each domain and the final codomain once when building
the core Pi terms. An explicit binder, even `(_ : A)`, still extends
the checking context. The generated function still goes through
kernel checking.

Agda 2.8.0 and all four agx evaluators accepted the original 121
definitions. Agda's separate internal check stopped in the imported
`Codata.Sized.Conat` with a blocked size constraint on `infinity`.
Agda double-checked [ArrowScope.computes](../../agda-oxide/semantics/elab/expressions/expression.agda),
and all modes checked the 190 definitions of that specification.

Among nine reduced programs, the checkers agreed on six successes
including a hidden arrow, repeated arrows and a later named binder.
Both explicit Pi variants and a false result were rejected.
See the [source tests](../../agda-oxide/semantics/elab/expressions/expression_test.ml)
and [paired measurements](../bench/history/2026_12_13_arrow_scope/README.md).
