# Check each clause body in its own left-hand side

Status: implemented for ordinary clauses, `with` and `rewrite` clauses,
`using` clauses and `where` blocks. Clauses that bind an interval
variable keep leaf checking. Clause functions keep precedence for the
clauses they cover.

Ag2O compiles all clauses of a definition into one case tree. It used to
check each body at the leaves that reach its clause. A leaf's context
is refined by the splits that earlier clauses caused. Agda 2.8.0 checks
each clause in its own context first (`checkClause`), and only then builds
the case tree for coverage (`coverageCheck`). The difference accepted
[`ex24`](../fixtures/owned/features/ch07_function_definitions/ex24_reject_catchall_body_refinement.agda)
and rejected programs that Agda accepts.

Clause functions ([decision 1350](1350_local_where_clause_context.md))
fixed the cases they recognize first. A specialized clause with a local
`where` block, or a pattern lambda in its right-hand side, became a helper
function checked under its own patterns. That covers `ex24`, the pair
decision
[`ex19_pair_decision`](../fixtures/owned/features/ch32_without_k/ex19_pair_decision.agda)
([measurements](../bench/history/2026_12_14_constructor_pattern_lambdas/README.md)),
and, for `with` auxiliaries, the list decision
[`ex31_list_decision`](../fixtures/owned/features/ch23_withabstraction/ex31_list_decision.agda)
with its rejection case `ex32_reject_branch_equality`
([measurements](../bench/history/2026_12_14_with_clause_context/README.md)).
A helper binds the auxiliary's parameters in telescope order, followed by
the parent's captured definitions. A selected leaf passes those parameters
and any arguments introduced after the initial context, and kernel
verification checks the call against the leaf's target.

Other bodies still relied on the leaf. For example, after `g true y = refl`,
`g x y = the (f x y ≡ y) refl` was accepted although Agda rejects it,
because the leaf knows that `x` is `false`.

## Decision

1. `Clauses.compile` checks the clauses of a problem with at least two
   clauses in source order before it compiles the case tree. Only a clause
   that an earlier clause may refine needs this. `may_refine` reports a
   constructor or literal of an earlier clause at a position where the
   later clause has a variable, unless differing constructors separate
   the rows first. It also reports any positions it cannot align. The
   clauses up to the last such clause are checked first, so that source
   order holds. Each clause is compiled alone in the `Own_context` mode,
   where a missing case is unreachable and the choice of split ignores
   coverage (`precomputed_cover`). Its single leaf has the clause's own
   left-hand side context Γ. That leaf checks the dot patterns and then the right-hand side:
   rewrites, `using`, `with`, the `where` block and the body, once. The
   checked tree, Γ, the clause's arguments, target and pattern-variable
   slots are kept in `Session.checked_clauses` while the case tree is
   compiled. Source order matters: a later clause can use an earlier
   clause's named `where` module.
2. At a leaf with context Δ that selects the clause, `instantiate_checked`
   builds a substitution σ from Γ to Δ. Slots of the problem's own context
   map to themselves, each argument to the leaf's argument in telescope
   order, and each pattern variable to the leaf's slot for the same
   variable. First-order matching of the argument values maps the other
   bound slots of Γ, and a defined slot maps to its value under σ. A
   negative rigid slot, which quotation uses for a placeholder outside
   every context, maps to itself.
3. The leaf compares every mapped argument and pattern variable, and the
   clause's target under σ with the leaf's target. It installs `body[σ]`
   only when all are convertible. Helpers such as `where` functions,
   with-functions and pattern lambdas are applications over Γ, so they are
   instantiated rather than declared again. A leaf that cannot determine σ
   checks the body again under its own refinement, as before.
4. `Fun.applyTo r (c y)` resolves an instance in its body. Instance search
   keeps what it found for the termination checker only when no trial can
   undo it. The single-clause compile therefore records metavariable
   solutions only until it reaches the leaf, and commits them there. If
   it never reaches the leaf, its solutions, metavariables and
   obligations are rolled back.

## Settled points

- Interval boundaries. A clause that binds an interval variable keeps leaf
  checking: its endpoints run the clauses before it through the case tree
  under construction (`point_split`), which a single-clause compile cannot
  see. A leaf under a path split also checks the body again.
- `Forward` trailing arguments. A clause alone introduces only its own
  arguments. The leaf forwards the arguments that other clauses introduced
  to the instantiated body, as `finish_rhs` does.
- Copatterns are checked through the clause bodies that the copattern
  translation produces. A clause's dot patterns are checked in Γ before its
  body, as Agda's left-hand side checker does. Upstream
  `IrrelevantFamilyIndex` reports the dot pattern again.
- Pending obligations. Instance, constructor and universe obligations
  raised in Γ remain in the session with Γ's context and are settled with
  the declaration. A body that later reaches several leaves shares one set
  of metavariables, as in Agda.
- Left-hand side failures. If the clause cannot be compiled alone, for
  example because a split is stuck or a constructor is impossible, the
  attempt is undone. The case tree then checks the clause and reports
  its error as before.
- A clause that has a clause function keeps it. That helper is already
  checked under the clause's own patterns. `Own_context` does not check
  that clause again.
- Cost: each clause that an earlier clause may refine, and those before
  it, is compiled once more on its own. A body that the case tree copies
  into several leaves is checked once. Computing coverage-driven split
  choices for a lone clause made the first version 2.2 times slower on
  `warning_triggers.agda`. `Own_context` therefore skips them.
  Measurements are in the
  [benchmark history](../bench/history/2026_12_14_clause_bodies_own_context/README.md).
- Termination reads the instantiated bodies. Arguments and pattern
  variables keep their leaf slots, so the call matrices match the earlier
  leaf bodies on the termination suite. Four owned HIR snapshots change
  without changing verdicts. Three share one set of metavariables for a
  catch-all body that the case tree copies, and one names another slot
  that holds the same variable.

## Evidence

Agda 2.8.0 accepts the pair and list-equality decisions and rejects the
`ex24` shape without `where`. It also rejects the variants where the later
clause's own `refl` makes the equation reflexive. Ag2O now gives the same
verdicts: `clauses_test.ml` covers all six, and `clauses.agda` keeps the
two accepted repros. The owned fixtures and 163 Cubical modules keep
their verdicts and output. The
[benchmark history](../bench/history/2026_12_14_clause_bodies_own_context/README.md)
records the details.
