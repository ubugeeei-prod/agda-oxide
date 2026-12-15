# Pass generalized variables to pattern lambdas in signatures

In the type of `Any-merge`, a pattern lambda inspects a pair and
applies the generalizable predicate `P` to its first field. The
signature gained an implicit parameter for `P`. The auxiliary function
still read a frozen metavariable in its branch. The two uses of the
predicate disagreed at Codata.Musical.Colist.Infinite-merge line 135.

Reuse the [suspension rule](0901_generalized_suspensions.md) for a
checked clause helper that introduced no other definitions. Insert
the generalized variables between the section and local parameters.
Move the function type and the decision tree together. A split slot
counts from the start of the context. A branch term and a refinement
offset count back from its end, including local fields and aliases.
Pass the original metavariables in that order at the reference, where
the enclosing signature can still solve or abstract them. Keep the
existing treatment of helpers with nested definitions and projected
clauses. These can need a coordinated change to multiple functions.

Agda 2.8.0 double-checked the original module and
[GeneralizedClause.computed](../../agda-oxide/semantics/elab/declarations/declarations.agda).
All four agx modes checked both files (53 and 79 definitions). On
seven reduced examples both checkers accepted four and rejected three.
The [tests](../../agda-oxide/semantics/elab/declarations/declarations_test.ml)
cover a predicate in a branch, a local binder under a section,
selecting the wrong field and leaving a hole. The original reduced
failure now has a hidden predicate parameter and no frozen hole in
the branch.

[Paired measurements](../bench/history/2026_12_13_generalized_clauses/README.md)
compare an explicit signature on both builds.
