# Check each clause body in its own left-hand side (proposed)

Status: the general approach is proposed. Ordinary local `where` blocks
use [clause functions](1350_local_where_clause_context.md) when earlier
clauses can specialize their context. The same path now checks a pattern
lambda in a direct right-hand side or inside applications, including grouped
arguments. The clause can itself contain constructor patterns, and
ordinary `with` auxiliaries use the same clause compiler.

Ag2O compiles all clauses of a definition into one case tree, then checks
each body at the leaves that reach its clause. A leaf's context is refined
by the splits that earlier clauses caused. Agda 2.8.0 checks each clause
in its own context first (`checkClause`), and only then builds the case
tree for coverage (`coverageCheck`). The difference previously accepted
[`ex24`](../fixtures/owned/features/ch07_function_definitions/ex24_reject_catchall_body_refinement.agda),
which is now in the rejection snapshot. It also led to false rejections.

The fixed example is `pair (yes _) (no ne) = no (λ { refl → ne refl })`
after `pair (yes refl) (yes refl)`. An earlier split equated the first
components, leaving the lambda with a reflexive equation that it could not
drop without K. The [feature case](../fixtures/owned/features/ch32_without_k/ex19_pair_decision.agda)
checks both branch results in Agda 2.8.0 and all four Ag2O evaluation modes.
[Measurements](../bench/history/2026_12_14_constructor_pattern_lambdas/README.md)

For a `with` auxiliary, compare rows by the telescope slots assigned to
their patterns. Reuse the original clause compiler to check a specialized
row by itself. The helper binds the auxiliary's parameters in telescope
order, followed by the parent's captured definitions. A selected leaf
passes the auxiliary parameters and any arguments introduced after the
initial context. Kernel verification checks the call against that leaf's
target.

The [list decision](../fixtures/owned/features/ch23_withabstraction/ex31_list_decision.agda)
checks the success branch and both failure branches in Agda 2.8.0 and the
four Ag2O evaluators. The [rejection case](../fixtures/owned/features/ch23_withabstraction/ex32_reject_branch_equality.agda)
checks that a lambda cannot prove equality using a refinement made by a
different branch.
[Measurements](../bench/history/2026_12_14_with_clause_context/README.md)

## Proposal

1. Before compiling the whole problem, compile each clause that has a body
   on its own, as `check_absurd_clauses` and `check_forced` already do, in
   a new clause mode. Its single leaf has the clause's own left-hand side
   context Γ. Check the body, its `where` block, `with` abstractions and
   rewrites there, once. Keep the elaborated body, its context and its
   pending obligations with the clause node.
2. Compile the case tree as now, with every row's body set aside. At a
   leaf with context Δ that selects a row, compute a substitution σ from
   Γ to Δ. Match the argument values of the leaf against the row's pattern
   values in Γ. The leaf refines the row's patterns, so first-order
   matching determines every variable of Γ that a pattern binds. A forced
   or dotted position is determined by the others.
3. Install `body[σ]` at the leaf without elaborating it again. Its
   helpers, such as `where` functions and with-functions, are applications
   over Γ's variables, so they are instantiated rather than declared again.
   Confirm the instantiated body with `Kernel.verify` against the leaf's
   target, which also guards the substitution.
4. Preserve the rejections and computation cases above. Add a case where
   a body depends on an index refined only by its own patterns.

## Open questions

- Copattern rows, `Forward` trailing arguments and interval boundaries of
  path clauses each build their leaf differently. Each needs its own Γ and
  matching, or keeps the current leaf checking until it has one.
- Instance and constructor obligations raised while checking a body in Γ
  must be settled in Γ. Then a leaf cannot leave them half solved.
- Checking each body once in Γ instead of at every leaf can be faster for
  definitions whose splits copy a row into many leaves. It adds one
  single-row compile per clause. Measure both on the Cubical sample.
- Termination reads the case tree's leaf bodies. Instantiated bodies keep
  the same calls, so the order should not change. Confirm on the
  termination suite.
