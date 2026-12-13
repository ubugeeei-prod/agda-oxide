# Share fixed evaluation rules across checking modes

The default checker used to pay for a second spine comparison, open
unused captures and quote the same face operand repeatedly. None of
these choices needs generated code. Make the same kernel decisions in
reference, projection, cached and native evaluation. Keep the default
mode, the optional case projection experiment, the interpreted Boolean
family selector and its native promotion distinct. The reference
evaluator still runs without native code. Comparing modes can no longer
serve as an independent test of the shared rules. Keep the previous
revision, explicit fallback cases and the specification models as
separate checks.

The semantic evidence remains the same.

* Use the installed field and generated pair trees in every mode.
  Observe a path at the requested point and preserve every argument
  and blocker if it stays neutral. See [paths](0997_path_observation.md)
  and [pairs](0977_copattern_pairs.md).
* Keep the [live capture bound](0984_operand_bounds.md), four opened
  lines and the direct map of nonvariant arguments in one evaluation
  scope, separate from Boolean promotion state. Only one conversion or
  operand evaluation owns them. A fork or imported image starts empty.
  Neither read nor publish a line during nested operand capture. Drop
  entries on both normal and exceptional exits. Only the entry solution
  state can hit. Rollback restores that state.
* Retain the guards on [face readback](0960_face_operands.md),
  [projected transport](0983_projected_reads.md), pending metas and
  [pruning](1002_projected_pruning.md). Keep full traversal for uniform
  face checks. An [inspected spine](1010_partial_spine_replay.md) must
  replay in full when a solving decision could matter. Keep the
  ordinary path for rewriting and syntax capture.

This follows the distinction between generic evaluation and EvalJIT
in the Dependent JIT Language Specification v0.1 §§14.5–14.7 and
[the attribution decision](1014_jit_attribution.md). The shared rules
can change whether a fixed budget suffices. They leave pending
equations, failure and exhaustion distinct. The [measurements](../bench/history/2026_12_13_common_evaluation/README.md)
compare complete checks on the same inputs. They do not establish
implementation refinement. The remaining cost of constructing the
first Woset solution is still open.
