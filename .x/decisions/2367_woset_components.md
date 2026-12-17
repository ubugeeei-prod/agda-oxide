# 2367. Keep completed solution scans and share nested line captures

The [projected handler trial](2361_projected_handlers.md) could rebase
a pair injected into a quotient. In Woset Simulation that exposed six
large readbacks of dependent lines and a larger quotation in termination
checking. The preconditions for avoiding these computations are available
on the first encounter. All three changes belong to ordinary checking.
They require no learning, EvalJIT plan, RuntimeJIT change or target rule.

## Clause members

The first experiment ran on `c741eaf5`, before the
[per-argument change](2365_termination_members.md). During component
discovery for `F/IsUpperBound`, the first possible
reference was a later declaration `j`. At that point the walk had already
inspected 34 solutions. The fallback evaluated them again, including
the solution of meta 69,812. Reading back this one solution hit the
million-visit diagnostic limit. The newer member walk can already
skip that readback, but scans the same proof again to do so.

Reuse the [earlier-definition criterion](2335_clause_visits.md) separately
for solutions completed before the first possible reference. Reserve
one of the 256 slots on entry and record the id only after visiting
the entire solution. Thus a partial walk through a nested solution
cannot establish absence for its parent. A step exception propagates.
Discard the list at the end of the clause inspection.

Keep the member walk from decision 2365. It visits each maximal
application of a solved meta under its actual binders. If the head
is on the completed list and all arguments are bare variables, the
call cannot contribute any group member. Those variables denote
plain levels. They cannot supply a group member, and neither can the
earlier definitions in the solution. Skip the second scan of this call.
For other heads and arguments keep the per-application reachability
test and subvalue inspection. An argument can supply a member or
disappear during reduction. Keep original instance terms, the guards
on Cubical paths, capture and rewriting, and the ordinary size-change
checks. No shortened term enters the clause or conversion.

[MemberVisits.keep-call](../../agda-oxide/semantics/elab/datatypes/termination_terms.agda)
proves the member query agrees given absence in the instantiated image.
It assumes that absence. The native tests cover an erased argument,
a forwarded argument, a recursive solution, and a shared argument followed by a
local helper. The helper example checks in all four modes in 3,000 steps.

## Open lines

A second projection closes a family over a fresh interval coordinate.
The old closure builder reached depth seven, then read back the entire
family. Raising the depth alone reached the capture limit. A trial with
a table of all intermediate syntax also worked but involved searching a
growing list and sharing potentially large application trees.

When the component itself is a lambda, allow depth 16. After the first
eight captures, look back at most eight cells for the identical value.
Only the ordinary independence check permits a capture. The newest cell
has index equal to the current count because the final environment is
reversed and the coordinate occupies slot zero. Later captures preserve
all previous indices. Keep 256 visits, 64 captures and at most 40 entries
per environment. The lookup costs at most eight identity checks and
allocates no table. Other roots keep depth six. Local failure still
selects readback and resource exhaustion still escapes.

[CaptureSlot.reuse](../../agda-oxide/semantics/core/eval/eval_function.agda)
proves the index rule under reversal and extension. An executable test
compares the reopened family with ordinary readback at three points,
checks eight distinct slots at depth 16 and requires fallback at 17.

## Projected solutions

With both consumers bounded, admit the earlier pair trial. Rebuild bare
levels and at most two layers of unary or binary constructors. Restore
source order from the reversed fields. Every constructor must predate
the target, and every field must pass the same recursive scope check.
Charge all syntax including the applications against the existing
768 visits. Never force a field during the copy. If a branch fails,
discard the copy and run the regular scope and occurrence checks.
The tests exercise field order after reopening, a deeper image, an
escaping level and a target occurrence.

## Checking retained arguments

While integrating the new retained-call observer from `c1467bac`,
the self-check required a model and a module test for `eval_observation`.
[ObservedOperands.agrees](../../agda-oxide/semantics/core/eval/eval_observation.agda)
checks that a list with no selected operands can be returned unchanged.
It assumes the observer and the supplied reduct. The native test checks
plain lists by physical identity, projections, calls, pending results
and the lossy and marked inference policies. This adds no production
evaluation rule.

## Evidence and open question

[Measurements and replay](../bench/history/2026_12_17_woset_components/README.md)
separate the common prefix, the pair trial, full budgets and completed
checks. In Simulation the new path reaches 65,500 assignments before
exhaustion. An exploratory trace finds another full-context assignment
with large variable-bound walks inside Glue transport. Can we keep the
dependent family closed through this assignment without copying its
proof or skipping the occurrence check? The models above cover individual
rules. They do not establish end-to-end refinement.
