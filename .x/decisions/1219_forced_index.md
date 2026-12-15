# Prefer a constructor to its inferred index

In `Cubical.Data.FinWeak.Properties`, two clauses distinguish a singleton
from a larger bound for `FD.zero`. A third clause matches `FD.suc p`
without writing the bound. With a neutral `n`, inspecting the predecessor
of `suc n` first prevented the third equation from computing. The proof
on line 49 needs that equation with the predecessor still open.

Agda 2.8.0 marks constructors inferred by index unification as lazy.
`Agda.TypeChecking.Coverage.Match.zipBlockingVars` combines that mark by
disjunction across candidate clauses. `Coverage.splitStrategy` tries
strict positions first. A small reproduction under
`-v tc.cover.strategy:20 -v tc.cover:15` showed the implicit index marked
lazy and argument 1 split first. Writing `{suc n}` in the last clause
instead made argument 0 strict and Agda rejected the open equation.

[Clause compilation](../../agda-oxide/semantics/elab/clauses/clauses.ml) recognizes
one case while introducing arguments. The first row has one active
constructor on the most recently introduced argument. At least one row
has no active pattern and every row next matches an explicit constructor.
The next domain must be a datatype with one index, directly applied to
that argument. Both binders must be relevant and retained. The ordinary
index unifier must refine the index to a constructor in every case.
A stuck, excluded or variable result leaves the original order intact.

Introduce the next argument before splitting and try the two candidates
in reverse order for this choice only. The row order, field order and
[partial coverage check](0615_choose_coverage_splits_as_upstream.md)
remain intact. The candidate scan and case checks consume steps.
This uses one additional index analysis on qualifying domains. More
general lazy patterns across intervening binders remain open.

[An open computation law](../../agda-oxide/semantics/elab/clauses/clauses.agda)
for `DependentCoverage.last-rank` checks by reflexivity in Agda 2.8.0 and
in the changed checker. It exercises the behavior without proving a
refinement of the compiler. [Source tests](../../agda-oxide/semantics/elab/clauses/clauses_test.ml)
also reject a strict index, a catch-all, an unforced index, a missing
case and incorrect reductions. See the [measurements](../bench/history/2026_12_14_forced_index/README.md).
