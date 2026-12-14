# Select solved evaluator operations during compilation

Add [a compiler library](../../agda-oxide/semantics/jit/eval/README.md)
that consumes the current solution of a full meta application. Keep
discovery and registration outside the evaluator's repeated call path.
The [previous experiment](1268_eval_jit_paths.md) attributed 63.73% of
the solved-leaf steps inside admitted paths to expressions headed by
PathP and primitive transport. The heads become visible after solving
a meta. Preserve the primitive reductions and specialize the argument
collection that follows from that observation.

## Separate three costs

* Register candidate actions per compiler batch. A two-level table maps
  a global ID and argument count to at most one action. Empty pages cost
  one directory entry. A duplicate fails without changing the prior
  entry. A miss never triggers a search through other candidates.
* Compile only at observed sites. Recheck the current solution identity,
  empty capture, lambda chain, visible head and definition shape.
  Preserve the evaluator's special cases for shared binary operands
  and potentially descending ternary applications by declining them.
  Reject unsupported keys, forms and lengths. Keep the operand table
  and witnesses with the prepared operation.
* Guard the actual site before native entry. Check the original call
  boundary, native mode, current arity, unique inference, reusable opening,
  solution, visibility and definition. Re-evaluate the current inputs.
  The compiled operation has no pointer to the registration table.
  The hot cost depends on the operations admitted at this site. More
  active sites, larger bodies and more guards can still cost time.

Keep the two recognized actions small. A neutral definition collects its
spine in reverse application order. A transport application uses the
kernel's existing reduction, including blocking and step accounting.
Both evaluate residual operands in the ordinary right-to-left order,
with fresh binding cells when required. Condition checks can fail
before entry. After entry resource exhaustion must propagate.

## Share a schedule across observed sites

When compiling a standalone batch, sort up to 512 site indices by
the action and the exact sequence of variable reads and residual
operand indices. At most eight instructions enter each comparison.
This costs O(n log n) at preparation and fills a direct array in input
order. Each distinct schedule gets one function. The guarded call
supplies the actual head and the site's own immutable operand table.
The sort never visits syntax, closures or solutions. Sharing an
instruction sequence leaves witnesses, invalidation and values local
to each site. Keep the single-site emitter for embedding an operation
inside a larger compiled path.

The [Agda model](../../agda-oxide/semantics/jit/eval/eval_jit.agda)
proves that resolving a schedule against a site's operand table
commutes with compiling its evaluation order. It assumes the table
covers all referenced slots. The implementation builds both together.
This leaves the compiler, loading and pairing of plans with functions
inside the trial's trust boundary.

## Evidence and limits

The [measurements](../bench/history/2026_12_14_eval_jit_rules/README.md)
compare two registrations with 65,538. The additional entries reduced
neither the hit count nor the available code budget on Woset. The
generated source digest, file size and live managed heap at the last
marker agreed. The larger index took 1.33% longer by median wall time
over three long pairs. Warm allocation in the two repeat pairs was
identical. The byte table trades slower compiler lookups for less
registration work and allocation at scale.
Both lookup and the prepared guard have checked zero-allocation contracts.

On Woset the two added rules saved 586 MB of cumulative allocation
against the previous plan and cost 1.86% more median wall time.
Keep the experiment outside the ordinary checker. On the synthetic
batch of 512 sites with eight distinct schedules, sharing reduced
source size by 97.28% and warm CPU time by 10.26% and 13.17% across
two runs. At eight sites sharing cost 8.23% and 13.91% more CPU.
Retain both choices. These measurements give no general threshold
for switching between them.

Follow *Demand-driven checking and JIT language specification v0.1*
(2026-12-12, §§14.5–14.7 and 22) and
[the attribution rule](1014_jit_attribution.md). The new library emits
checker operations. It never compiles a user program, publishes evidence
or makes a conversion decision. The timed driver explicitly adopts
the generated results under TrustedEval. The independent differential
run returns ordinary answers. The installed checker has no dependency
on the new library. The only change in its existing evaluator checks
an allocation contract on the shared guard.

Which schedules repay the cost of materialization and guarding a
real body? The active benchmark fixes the mix of eight schedules.
Measure many distinct shapes and competition for the bounded Woset
batch before raising the limit. Keep an ordinary fallback for
overlapping patterns until another bounded key can discriminate them.
