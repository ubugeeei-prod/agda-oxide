# Generalize explicit types and check nested displays

## Signatures

Agda's `TypeChecking.Generalize.computeGeneralization` looks for
fresh open sort metavariables. If elaborating a variable signature
creates no metas, that set is empty. The existing recognition of
explicit level telescopes remains necessary for a universe indexed
by a previously declared generalizable level. Other fresh metas keep
the conservative refusal. This covers function types such as
`I → Level` without relying on a primitive's spelling.

## Display checks

The scope and display rules in Agda's `Syntax.Translation.ConcreteToAbstract`
and `TypeChecking.Rules.Display` resolve names and convert display
patterns, including nested defined applications. The recursion test
in `TypeChecking.Monad.Signature.addDisplayForm` follows right-hand
side names. These forms change presentation only.

Check aliases of postulates, including hidden arguments, by their
resolved definition and telescope. For a postulate with a nested
qualified pattern, resolve the module, its compiled member and the
constant argument. Admit up to eight distinct variables and require a
permutation of those variables after the local target function.
A separated dot, a missing definition or a discarded variable still
forces refusal under fatal warnings.

Keep alias-to-postulate displays above postulate-to-function displays
in the order of supported forms. A function can refer only to an
earlier function in an application display, and an application target
cannot be a postulate alias. This also refuses some acyclic displays.
More permissive checking would need a bounded dependency graph. The
colocated safe specification proves transitivity and irreflexivity of
the model order. It does not prove the parser's classification.

## Absurd lambdas

An empty pattern on the left of a clause can make its right-hand side
illegal. Empty parentheses in a parsed absurd lambda in the body have
a separate meaning. Mark only the parentheses of those lambdas while
visiting ordinary applications, parentheses, lambda bodies and do
results. The domain still has to be empty. A surrounding clause's
patterns and later clauses retain their own warning positions.

[Checks and measurements](../bench/history/2026_12_16_kitcat_base/README.md)
cover the accepted modules and remaining limits.
