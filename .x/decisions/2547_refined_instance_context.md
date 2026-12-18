# Infer closed instance evidence under a refined eta record

In Mint Soundness Properties Substitutions a split replaces one
projection of an eta record by a blocked list fold. The inverse cannot
recover that field. The type of the length argument, its level and
the length instance are independent of the entire context.

After ordinary inversion fails, allow one such record among bare
variables. Check each remaining projection against the same owner,
field number and declared projection. Require relevant fields and
eta. Read the proposed type, constant level or eta witness with an
empty inverse so an escaping variable still blocks the solution.
Exclude kept metas, active rewrites and operand capture.

The rename suite covers a closed type, level and witness, a mismatched
projection, an irrelevant field and an escaping argument. An earlier
trial threw on a synthetic constructor in an existing test. Check the
global before reading its constructor metadata. Rename, unify, metas,
clauses, abstraction, declarations and elab tests passed. The pinned
module now reaches line 265 from line 241. It still fails conversion.

The control used 0.0025 seconds more user CPU on average with fewer
retired instructions. The cost on repeated failed inversions remains
unmeasured.

See the [control measurements](../bench/history/2026_12_18_refined_instance_context/README.md).
