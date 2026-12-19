# 2824. Keep named predicates in generalized parameter types

In EilenbergMacLane.Properties at 1050:39, the equivalence determines
two implicit abelian groups. Ordinary readback of the generalized
telescope reduced IsAbGroupEquiv to a group homomorphism. The
commutativity fields disappeared and both stayed unsolved.

Agda 2.8.0's conversion trace on the extracted copatterns compares
the predicates under the second component of Sigma. Expose the
parameter head, then use signature readback in lossy mode. This keeps
the nested calls available to the existing transactional comparison.
Retaining the outer call too allowed a plain projection to determine a
hidden field in a control that Agda rejects. Discard that approach.

The reduced test keeps a named predicate under a lambda. In all four
modes it agrees with Agda on acceptance and on both rejections after
inlining the predicate or removing lossy inference. A separate variant
with two independently indexed pairs still leaves hidden fields open
where Agda infers them. CupProductTensor stops at 236:32. See the
[control](../bench/history/2026_12_20_cubical_em_properties/README.md).
