# Keep the result of function transport independent of unused arguments

## Decision

Use the checked codomain to decide whether the result line needs the
transported argument. In ordinary unique inference, inspect slot zero
of the body **before** opening the codomain. The existing bounded
[slot analysis](../../agda-oxide/semantics/core/eval/eval_limits.ml)
includes terms on Pi binders, accounts for binder depth and treats an
unknown mask as all slots live. A clear bit proves that this body
cannot read its argument.

For that case, instantiate with the erased value and quote at depth
`size + 1`. The only new binder is the point i. This constructs
`λ i → B i` directly, so opening the result needs no filler. The
base function still receives the transported argument at the initial
endpoint. Keep normal application during operand capture, rewriting,
marked and lossy inference, or whenever the slot can be live.

## Environment layout

The [shared descending environment](2439_identity_environments.md)
belongs to the quoted domain and codomain. Two list appends used to
copy its spine into the filler and the result. Both copies also lost
the identity used by the level walker.

- The filler has four captures in order, the domain line, face,
  argument and domain level. The capture index under d binders is
  d plus the slot. Only the domain line needs the outer variables.
- For a dependent result, close the ordinary body over its original
  outer environment with i outside x. This preserves every index,
  including under nested binders. The result applies slot 2 to i,
  then supplies slot 1 directly for an interval or applied to i for
  a fibrant domain. With an empty outer context the ordinary lambda
  can be placed directly in the application.
- Lossy inference keeps its bounded abstraction with the same ordinary
  fallback. This family already contains everything it needs.

For context size n, extra list construction falls from O(n) per
append to O(1). The slot analysis visits at most 64 syntax nodes.
Quotation, the base call and constructing the original identity
environment beyond its shared range retain their own costs. The
additional family application can cost work on dependent inputs.

## Ownership and evidence

The decision needs only the current term and evaluator mode. It
belongs in the common evaluator. EvalJIT still checks observed costs
and suffix identity as in [decision 2439](2439_identity_environments.md).
RuntimeJIT is unchanged. This follows sections 9.4, 14.7 and 22.4 of
the owner's *Dependent JIT Language Specification v0.1*.

The existing `TransportFunction.pi-arrow` in
[eval_function.agda](../../agda-oxide/semantics/core/eval/eval_function.agda)
states the nondependent result rule even if both lines vary.
`CaptureSlot.trim` compares the old and new lookups under an arbitrary
binder prefix. `CaptureSlot.omit` assumes that reads beyond slot zero
determine the body. These statements do not prove the native mask
analysis or the evaluator. Tests compare with direct substitution
in four modes and check capture, active rewriting, the 64-node
boundary, open Pi levels and contexts beyond the shared table.

[Measurements](../bench/history/2026_12_18_line_arguments/README.md)
separate the copying changes from avoiding the application. The latter
accounts for most of the instruction reduction. The matched resident
peak rose in the integrated pair. More Glue images fit the same
budget, with no increase in completed solves.

## Open question

The initial endpoint is still needed on this trace. Can repeated
applications of the same domain line at that endpoint share work
under the current solver state, face and observation boundaries?
Measure repeated inputs and the cost of a guard before retaining any
new state.
