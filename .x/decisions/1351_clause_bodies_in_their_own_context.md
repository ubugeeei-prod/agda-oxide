# Check each clause body in its own left-hand side (proposed)

Status: the general approach is proposed. Ordinary local `where` blocks
use [clause functions](1350_local_where_clause_context.md) when earlier
clauses can specialize their context.

Ag2O compiles all clauses of a definition into one case tree, then checks
each body at the leaves that reach its clause. A leaf's context is refined
by the splits that earlier clauses caused. Agda 2.8.0 checks each clause
in its own context first (`checkClause`), and only then builds the case
tree for coverage (`coverageCheck`). The difference previously accepted
[`ex24`](../fixtures/owned/features/ch07_function_definitions/ex24_reject_catchall_body_refinement.agda),
which is now in the rejection snapshot. The context difference also
rejects programs that Agda accepts:

- `pair (yes _) (no ne) = no (λ { refl → ne refl })` after a clause
  `pair (yes refl) (yes refl)`: the leaf has unified `c` with `c′`, so the
  pattern lambda meets `c = c` and cannot drop it without K (lane B,
  [decision 1332](1332_typed_declarative_ui.md)).
- A pattern lambda on `refl` after a `with` match in a decidable list
  equality ([Markdown lane](../bench/history/2026_12_14_agda_markdown/README.md)).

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
4. Preserve the rejection of `ex24`. Add regression tests for the two
   repros above and a case where a body depends on an index refined only
   by its own patterns.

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
