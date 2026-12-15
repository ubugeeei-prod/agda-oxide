# Classify Boolean family calls when installing a visible tree

The [family evaluator](0707_semantic_jit_trials.md) recognizes a unary
constructor split whose two branches return globals. Previously, the
collector sent every one-argument function through the general definition
entry in cached and native modes. Most such functions could use the
[direct binder entry](0921_case_argument_bindings.md) immediately.

Classify the two-leaf split alongside the existing
[field-call recognition](0936_record_field_calls.md). The shapes are
disjoint, so one field in the global holds either plan or the ordinary
case. The plan has no native code, call counters or argument values.
The active tree, the signature and the constructor information can change.
At selection time require the same immutable tree, a matching domain and
universe codomain, a registered nullary Boolean constructor with the
expected datatype and ordinal, and no active constructor rewriting.
Withheld trees, other arities and misses retain the ordinary reduction.
A function installed outside this path can still be evaluated directly.

Keep the sixteen promotion slots private to each evaluator. Reinstalling
the same tree can reuse its slot. Verify a native proposal against the
leaf before spending the body step and reading the current global. This
applies the guard and evaluator requirements of Dependent JIT Language
Specification v0.1 §§14.5–14.7. The [FamilyEntry model](../../agda-oxide/semantics/core/eval/eval.agda)
assumes the current guarded tree. It relates candidate checking and
fallback to the ordinary branch at both zero and positive fuel. The
[executable tests](../../agda-oxide/semantics/core/eval/eval_test.ml) cover
tree and type changes, a fork, constructor rewriting and depth. Native
generation and the representation of physical identity are outside the model.

On Data.Rational.Solver, adding classification after the demand change
saved 54,088,600 allocated bytes and 0.96% of retired instructions.
The other three checks changed by less than 0.2% in instructions. The
reference evaluator remains the default. The largest reduction is shared
by all modes and comes from [operand demand](0948_solved_family_demand.md).
[Results and controls](../bench/history/2026_12_13_evaluator_demand/README.md#classify-boolean-families-at-installation)
