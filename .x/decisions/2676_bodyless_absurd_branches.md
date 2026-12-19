# Recognize absurd patterns in bodyless lambda branches

A branch such as `λ { () }` has no right-hand side. Apply the same
pattern traversal used for bodyless function clauses when deciding
`AbsurdPatternRequiresAbsentRHS`. Keep the mark local to each branch.
Branches with an expression still require a warning decision and the
pattern checker still has to establish that the domain is empty.

Agda 2.8.0 and the release checker accepted an empty-domain branch
passed as an argument under `-Werror`. Both rejected an inhabited
domain. Adding a right-hand side produced the named warning upstream
and the existing unsupported warning decision here. Emitting the
precise warning with a right-hand side remains open.

The warning, option, declaration and elaboration suites passed.
[Package evidence and controls](../bench/history/2026_12_19_cubical_mini_absurd_branches/README.md)
cover the finite choice example.
