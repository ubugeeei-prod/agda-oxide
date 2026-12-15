# Share readback under sibling faces

In Cubical.Foundations.Cubes, adding fillCube4 after the 229-line prefix
cost 3,277,998 steps at 4dfd2449. Eight substitutions each spent 406,905
steps quoting a lambda and none evaluating its quotation to a lambda.
Use a local plan for each of the two operands in a partial comparison.
Read the operand back on first demand and evaluate the syntax separately
in each face environment. Direct assignments to a path point or the left
extent of a saturated partial union can select a branch before readback.
A partial union tests the left extent first, including on overlaps.
All maps still compare both sides with the canonical proof.

Cached and native modes can use the plan without active rewriting or
operand capture. Reference and projection modes continue to read back
every operand. Two syntax slots live only within this comparison. Within
that scope globals are fixed, nested successful assignments advance the
solution count, and a failed trial restores both the slots it modified
and the counter. No count is used as a revision across separate comparisons.
A blocked head or an unknown point follows ordinary evaluation.
These are the guarded open-term conditions of Dependent JIT Language
Specification v0.1 §§14.5–14.7.

The [model](../../agda-oxide/semantics/core/unify/unify.agda) proves that stable
readback preserves every restricted result. The guard and stability of the
solver are assumptions of the model. The [tests](../../agda-oxide/semantics/core/unify/unify_test.ml)
compare ordinary and specialized operands, opposite endpoints, extra
arguments, blockers, fuel and invalidation on a solve. Agda 2.8.0 with
double checking and agx both accepted the specification.
[Measurements](../bench/history/2026_12_13_cubical_demand/README.md#face-substitution)
include the full import closure. The remaining first readback can still
be expensive. A way to bypass it for arbitrary closures remains open.
