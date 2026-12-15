# Select a dependent pair field through one forwarding clause

The [demand trace](../bench/history/2026_12_13_projected_demand/README.md)
locates three evaluations under two uses of a path-derived equivalence.
They have different continuations. No readback cache or identification
of equivalent operands is needed. Each expensive call selects a field
of a generated pair behind one forwarding function.

In cached and native evaluation, extend the existing immediate projection
of an application. Require a visible, non-builtin function of at most 32
plain binders, supplied up to its last argument. The body must pass
exactly those arguments to a global in order. Inspect the current clause
on each attempt. Use the existing eta producer checks on the target and
optional second projection. A miss keeps the ordinary application.
Pay for the wrapper's step and depth as well as the selected calls.
Keep the rewrite and syntax capture exclusions. Neither type checking
the operand nor the definition of the skipped helper changes.

This specializes the projection observation described in
[0989](0989_dependent_demand.md), following the Dependent JIT Language
Specification v0.1 §§4.3–4.4 and 9.4. The Agda equation in
[EtaFields](../../agda-oxide/semantics/core/eval/eval.agda) assumes equality
of the argument tuples. The executable cases check the recognizer,
including mutation, sealing, arity, capture and fuel. They do not prove
a refinement of the evaluator. The full Simulation root still runs out
of steps later, with higher cumulative allocation. Investigate the
later conversion separately before extending the wrapper depth.
