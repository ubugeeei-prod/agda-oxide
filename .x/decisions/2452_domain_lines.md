# Share a Glue domain line across a dependent function transport

## The repeated work

[Decision 2445](2445_line_arguments.md) removes the filler from the
result when the checked body ignores x. Six small bodies that do
read x grew past the slot analysis bound during quotation. In two
of them, opening the closure spent zero steps and reading it back
spent 6,712,936 steps in total. Both returned a Pi whose domain and
PathP family refer to the same Glue value as the filler. Each
reference occurs at a different binder depth.

The two calls have the same shallow closure hash. Their other live
capture is a rigid level in one call and an applied meta in the
other. Reusing the whole result on this evidence would be unsound.

## Decision

Factor out the domain within one call to
[function transport](../../agda-oxide/semantics/core/eval/eval_function.ml).
For a fibrant domain A and a dependent result B, produce a family
under the fresh point i, a parameter for A i and the argument x.
When opening the result at p, supply A p and the filler at p.
The filler uses that same line A at its own points. Other captures
still go through ordinary quotation under i.

- Use the existing bounded slot mask under unique inference without
  operand capture or rewriting. Bit zero names x. Skip unknown masks,
  independent results and bodies with no live outer slot.
- Require an unsealed Glue primitive with exactly six applications.
  Peek at live cells without forcing them. Replace each physical
  alias by a rigid at level `size + 1`. A structural match or a
  suspended operand gives no evidence of identity.
- The point has level `size` and x has level `size + 2`. Quote at
  `size + 3`. In the result lambda the point occupies slot 0, the
  filler slot 1, the family slot 2 and the domain line slot 3.
  The original base application at the initial endpoint stays intact.
- Use the existing bounded component closer for the shared domain.
  It can capture independent proofs directly. It falls back to
  ordinary domain quotation on unsupported shapes or local limits.
  Step exhaustion still propagates to the caller.

The mask already visits at most 64 syntax nodes. For highest live
outer slot k (one based), selection takes O(k) time and stack,
bounded by the machine integer mask. It copies only through the
last hit and shares the tail. A miss returns the original list.
The component closer has a budget of 256 visits and 64 captures,
separate from scope checks and any fallback quotation. No table or
observation survives the transport to influence another call.

## Evidence and scope

[Measurements and rejected variants](../bench/history/2026_12_18_domain_lines/README.md)
show why both steps matter. Sharing only the first capture saves
more fuel in one trial, but spends more instructions and reaches a
higher resident peak. Closing the domain and finding aliases under
other term shapes also reduces work inside Glue comparisons.

`SharedDomain.reopen` and `SharedDomain.result` in
[the Agda model](../../agda-oxide/semantics/core/eval/eval_function.agda)
prove pointwise substitution of any selected copies of one line
and extension by the filler. They assume a valid selection and
abstraction. [Executable tests](../../agda-oxide/semantics/core/eval/eval_glue_test.ml)
exercise the slot layout, open levels, different domains, capture,
step limits, both endpoints and an interior point in four evaluator
modes. Neither check proves refinement of the complete evaluator.

Identity, liveness and mode are all available from one input. This
rule belongs to the shared evaluator under sections 9.4, 14.7 and
22.4 of the owner's *Dependent JIT Language Specification v0.1*.
It needs no EvalJIT history and makes no change to RuntimeJIT.

## Open question

Most of the step reduction occurs early. After image 1,108, 83.87%
of steps to the cut are between the previous face walk and the next
Glue prefix check. Of 224 stack samples in these intervals, 92 show
a bound walk directly under
[record line opening](../../agda-oxide/semantics/core/eval/eval_fields.ml).
How often is the same family reopened under the same solver state?
Separate fresh families from misses of the existing local table
before considering wider reuse or an EvalJIT guard.
