# Measure checker improvements and JIT compilation separately

Use the terminology of *Demand-driven checking and JIT language
specification v0.1* (2026-12-12, §§0.4, 1, 14, 22 and 25). JIT means
generating code during a session in response to demand or a profile.
Specialization is optional. A profile name also carries requirements
for native execution, validation and publication. The experiments below
cover parts of these profiles.

* **Ordinary checking.** Attribute avoided demands, smaller solutions,
  interpreted evaluation plans, cache reuse and fewer conversion walks
  to the algorithm that saves the work. For example, the
  [unifier change](1010_partial_spine_replay.md) saves a second traversal
  with code generation disabled. Its 8.30% reduction in aggregate Cubical
  steps was measured in native mode.
* **EvalJIT.** Identify the generated code and the kernel operation it
  implements. The [Boolean selector](0955_installed_family_calls.md)
  proposes a global id. The evaluator checks it against the current
  leaf. An accepted proposal still spends the body step.
* **RuntimeJIT.** Measure native materialization and publication of a
  checked user program separately from checking it. The current
  [scalar path](0833_prepared_scalar_leaves.md) specializes checked
  entries and selects tagged values. It supplies an interpreted control
  for a future native entry.

## How to compare

Keep the input, imports, elaboration policy, budgets and required outputs
fixed. Use reference evaluation to check behavior. Compare the same
interpreter before and after an algorithm change. Then hold the algorithm
fixed and switch only code generation. At 36853584 these two modes are
`cached` and `native`. Recheck that distinction when adding new paths.
Compare runtime specialization separately. Include guard failures,
fallback, compilation time, code size and retention alongside cold and
warm timings when assessing new generated code.

## What to try in Woset

The [measurements](../bench/history/2026_12_13_jit_attribution/README.md)
found zero selector calls inside the first large implicit assignment.
First trace which results of variable-headed applications must survive
readback. Test compact solutions against the
[scope, occurrence and rollback conditions](1004_woset_solution_demand.md).
Check whether the hot bodies remain after removing unnecessary work.

For EvalJIT, compare an interpreted application plan with code generated
for the same repeated definition-headed body. Pass the current environment
and arguments on each call. A repeated body alone licenses neither result
reuse nor an assumption that its inputs are checked. For direct compilation
require an admitted definition or a checked subterm with its context.
For an internal evaluator preserve open neutrals, closures, permitted
unfolding, exact primitives and blocked outcomes. Specify TrustedEval or
CertificateEval and the fallback before trusting a result. Does any
remaining body repay generation, dispatch and validation across calls?
