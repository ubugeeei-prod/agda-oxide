# Restrict the observed field of a quoted Glue system

On the [previous build](1248_projected_faces.md), late Woset retries
entered standalone lambda restriction 1,311,050 times. The 64-node
capture walk never produced a usable mask for those whole bodies.
A longer diagnostic walk found four mentioned slots in each of 1,280
sampled closures. All 304 compound captures were outside those sets.
Every body mentioned the coordinate.
See the [samples and trials](../bench/history/2026_12_14_face_slots/README.md).

## Decide what will be observed first

In ordinary Glue conversion, a face assignment and an immediate
application to canonical evidence are already available. Readback
can put the whole partial union inside the lambda, with the interval
variable in the first environment slot. In this representation the
previous rule for a captured neutral union cannot see the split.

For a singleton assignment to that slot, require the exact expression
`(~ i, i)` under the proof binder, an erased level and final proof,
the registered visible union and a visible negation with the same
endpoint kit. Check both endpoint definitions. Only use the existing
long-conversion path with unique call inference, stable openings,
no operand capture and no rewriting. The zero endpoint selects the
left partial element and one selects the right.

The selected branch must be a lambda returning a literal two-field
record. Check its visible constructor, defined record, field index,
projection identity and relevance. Evaluate just that field. Both the
branch proof and the outer proof precede the assigned endpoint in
its environment. They receive canonical erased evidence. Preserve the
original tail, including any unused captures. Conversion still compares
both side types and both equivalences in order on every face.

## Prove that retaining the tail is sufficient

Scan at most 48 cells including the coordinate, stopping earlier if
the integer mask would overflow. Other bare rigid levels and bare
global heads are fixed by substitution. Mark every other position,
including another copy of the assigned variable. When any bit is set,
collect references in the selected expression under two binders with
the existing bounded syntax walk. A possible intersection, including
an unknown reference set, returns to ordinary substitution. Charge
one step per examined cell and one for selection on a hit.

[FaceSlots.selected](../../agda-oxide/semantics/core/unify/unify.agda)
establishes lookup agreement under both proofs and the endpoint for
any field computed from covered reads. The correspondence between
actual syntax and those reads remains a premise. The
[executable tests](../../agda-oxide/semantics/core/unify/unify_test.ml)
check both endpoints, both projections, proof slots, nested binders,
ambiguous captures, resource limits, hidden definitions, ordinary
fallback, solving and mismatch.

This is local conversion in all four modes. The owner's *Dependent
JIT Language Specification v0.1*, sections 9.4, 14.7 and 22, separates
these decisions from wake conditions, persistent result reuse and
compiled evaluation. No runtime artifact is generated.

## Evidence and limits

Across three alternating pairs at the eighth return, median process
CPU fell 2.34%, steps fell 5.89% and cumulative allocation fell
2.63% (4.70 GB). Live bytes increased by eight. Extending the mask
walk over the entire body reduced the step count further but
allocated 2.99 GB more than the baseline. Retain the short walk
and charge every inspected cell. The rule avoids constructing
values on the discarded path. It retains the tail of the original
closure and provides no evidence for a smaller live graph.

The six completed controls preserve output, steps and allocation.
Median total CPU rose 0.54% in reference mode. The Woset comparison
only measures progress through the specified return. A 650 million
step limit still stops the full check.

## Open question

The gap between the sixth and seventh returns still costs
100,463,347 steps, down from 111,045,683. How much of it constructs
the same dependent field again at a different binder depth? Any
future reuse must account for the renaming, pending projections and
solver state. Matching counts alone cannot justify skipping an
equation.
