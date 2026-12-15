# Parse inline where declarations in their own layout block

`Test.Monoid` puts an `open import` beside an inline instance block in
the same where clause. The parser's special case for `where instance`
read one declaration at the enclosing clause's indentation. It left
the aligned import after that declaration, where the parser rejected it.

Use the ordinary tentative layout block for every local where clause.
The instance keyword sets the where block's column. Its declarations
can still start on a following line left of that keyword but inside the
enclosing clause, as required by [decision 0245](0245_clause_local_instances.md).
An import at the where block's column becomes a sibling of the
instance declaration. The following top-level clause remains a sibling
of the enclosing clause.

Pinned Agda 2.8.0 accepts the isolated reproduction and the colocated
instance proofs with `--safe --double-check`. A fresh `--safe` check of
the original `Test/Monoid.agda` completes with upstream stdlib cubical
compatibility warnings. The four Ag2O evaluators accept the reproduction,
the original `Test/Monoid.agda` with 12 definitions, and the existing
`instances.agda` with 72 definitions. The parser regression test checks
the local block and the following clause. The existing parser depth and
node limit tests still pass.

The class library umbrella advances past `Test.Monoid` to an unresolved
`Bifunctor` instance in `Test/Functor.agda:19:10`.

[Paired process timings](../bench/history/2026_12_15_inline_where_layout/README.md)
