# Reclose handlers under projected calls

[The preceding endpoint work](2354_projected_endpoints.md) let Woset
Simulation solve its first large group of records. The next assignment
entered the full-context renamer. A projected quotient recursor still
contained functions witnessing that its result respects the relation in
each argument. Opening one of them on fresh variables produced a large
equality proof just to put a call in the solution.

## Decision

Keep the application in a handler of four arguments, the shape for three
points and a relation witness. This is a selection heuristic. Safety
comes from the scope and occurrence checks below. Use the full inverse
in Cubical, unique inference, a rigidly blocked call with an outer
projection, and no rewriting or operand capture. Stop carrying this hint
at the next binder. The elaborator and ordinary evaluator know the
required facts at the first call. No profile, EvalJIT plan, RuntimeJIT
code or CPU-specific operation is involved.

* At the end of a group record the global and meta counts together.
  Wait for positivity, termination, pending declarations and coinductive
  boundaries. Avoid trials, nesting, open mutual groups, quoted patterns
  and postponed equations. A surrounding module may still own deferred
  parameters. Check that each is solved or frozen, allowing 32 ranges
  and entries in total and charging a step for each parameter. Keep the
  previous boundary on uncertainty. A fresh evaluation scope starts
  with this optimization disabled.
* The target's birth must be at or after the recorded meta count.
  A replacement for an older meta can inherit its birth. Only reference
  definitions, constructors and projections below the recorded global
  count. These completed declarations predate the target.
* Reindex a captured bare level under the new binders. Also accept a
  single earlier constructor applied to one bare level, as in the
  injection of a point into a quotient. Only inspect raw cells. Inline
  solved lambdas from empty environments, resetting the local depth
  and forbidding captures in their bodies. Reject the target even
  through another solution. No environment or meta node survives the
  copy. Drop [open levels inherited from a Pi](1058_reclosed_lambda.md)
  on lambdas. Leave tactics and actual Pi types to ordinary renaming.
* Limit each attempt to 768 charged visits, depth 64 and the first 32
  environment slots. A unary image pays for two extra nodes. This
  bounds the work even when instantiations duplicate a solution. On
  unsupported syntax, captures or a local limit, discard the partial
  copy and open the original closure with the ordinary checks. Propagate
  exhaustion of the module budget.

## Evidence

[The measurements](../bench/history/2026_12_17_projected_handlers/README.md)
cover the first assignment, delivery of the following solutions, a family
of completed checks and the overhead for small inputs. The first pair of
handlers takes 589 visits each. In a later call the same bare-level rule
missed an injected point. Admitting just that one extra shape moved the
stopping point from 65,366 to 65,413 assignments.

[Handler.reopen](../../agda-oxide/semantics/core/rename/rename.agda)
proves the lookup for one captured level under arbitrary binders. The
[renamer tests](../../agda-oxide/semantics/core/rename/rename_solutions_test.ml)
exercise substitution, reopening, target occurrence, constructor fields,
later declarations, inherited births, capture, bounds and exhaustion.
A [source test](../../agda-oxide/semantics/elab/constraints/metas_endpoint_types_test.ml)
checks the inference of the projected image in all four ordinary modes.
The lookup proof covers only the variable rule. The tests do not establish
a full refinement of the renamer.

## Trial and open question

The [pair trial](../bench/history/2026_12_17_projected_handlers/README.md#trial-on-a-pair-inside-an-injection)
recovers an injected pair in 4,737 steps. It exposes two intervals
allocating 8.53 GB together and then a quotation of over a million
visits. At the same 530 million step budget, peak RSS rises 21.59%.
The trial advances 20 more assignments. The totals include the new
work, so they cannot show that the copy itself is expensive.

Keep this extension experimental. The next question is whether the
repeated record openings in the quotation require distinct families,
or whether the evaluator could share more completed bounds within
their lifetime. Count live slots, distinct families and invalidations
before changing the reuse policy.
