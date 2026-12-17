# Share completed transport base inspections during one retry pass

## Motivation

[Whole path retries](2460_path_retries.md) still leave 253,357,554 steps
at two applications of `≺RespectsEquiv` in Cubical Woset Simulation.
Nested operations overlap. Charging each step to the innermost observed
phase gives 19,992,388 steps for restricting face operands and
138,608,843 for inspecting transport bases. Only 911 of the 4,560,038
base inspections account for 130,266,526 of those steps.

The bases reappear under different inspections and sometimes in
different pending equations. Retaining identical partial application
spines saved only 92,848 steps. [The measurements](../bench/history/2026_12_18_transport_bases/README.md)
show that checking two independently built graphs against a completed
comparison pays for a much larger part of the traversal.

## Evidence and lifetime

[Unify.retry](../../agda-oxide/semantics/core/unify/unify.ml) installs
an empty table for one pass over the queue. Restore the enclosing
table on both exits. Ordinary comparisons, wakeups outside a pass
and other passes receive no entry from this pass.

[Unify_transport](../../agda-oxide/semantics/core/unify/unify_transport.ml)
preserves the comparison order. Check the universe, family and face
before considering a completed base. Require unprojected transports,
matching two-field constructors and an inspection that has requested
no solving replay. Keep the usual record-line opening guards. Require
unique inference and exclude endpoint reads and flexible scrutinees.

Admit a completed read only if all of the following hold.

- It cost at least 65,536 steps after the lookup. The inspection still
  has no replay request. A failed inner branch that consulted solving
  or read absolute argument depth prevents admission too.
- The solution state, retraction epoch, meta frontier and pending list
  have stayed the same. Recheck them on lookup along with the binder
  level, source origin and inversion depth.
- The four direct fields are available without demanding a suspended
  operand. Reject pending calls and lambda or Pi environments longer
  than 16 cells. This inexpensive test limits a source of retention.
  A short environment can still reference a large graph.

Use [the path comparison](../../agda-oxide/semantics/core/unify/unify_spines.ml)
on ordered pairs of raw values. Compare old left to new left and
old right to new right without reading solutions. A short hash may
select an internal bucket. Only equality checks can authorize a hit.
A hit charges one more step and propagates the saved relative stack
bound into the current conversion. Require room for that bound and
the 256-level graph probe margin even if the new caller is shallower.
Each conversion starts with its own peak.

Retain the latest 32 admissions. Limit one search to 8,192 graph
steps and all unsuccessful probes against one entry to another
8,192 in total. Hits do not refresh the entry. A local limit
resumes ordinary conversion. Exhaustion of the global step or depth
budget propagates. The number of candidates and the probe cost are
bounded independently of the pending queue length.

## Scope and evidence

The selected policy saves 32.09% of Woset root steps and 32.24% of
process instructions. Median peak RSS increases 9.58%. The five
completed controls have unchanged root steps. See the benchmark for
the retention experiments and the small instruction regressions.

Sections 9.4, 14.7 and 22.4 of the owner's *Dependent JIT Language
Specification v0.1* separate retry scheduling, previous results and
compiled evaluation. The current inputs and a checked comparison
justify this optimization. Keep it in shared conversion. Neither
EvalJIT nor RuntimeJIT acquires a plan or changes its trust boundary.

The [local Agda model](../../agda-oxide/semantics/core/unify/unify_transport.agda)
transfers a mode-independent success on the same ordered inputs and
preserves the failure branch of a preceding check. It assumes key
agreement and independence from argument depth. [Native tests](../../agda-oxide/semantics/core/unify/unify_transport_test.ml)
exercise real retries and individual guards, including rollback,
replay, stack propagation, retention limits and resource failure.
End-to-end refinement remains open.

## Open question

Can the remaining 401 expensive base inspections share smaller
subcomparisons without retaining more of the original graphs? Measure
which field and which syntax or environment mismatch first prevents
reuse. The extra peak memory makes increasing the table a poor
default.
