# Compare calls blocked on a constructorless split

In Cubical.CW.Instances.Empty, projecting the proof from
`uninhabEquiv _ (λ{()})` leaves a map implicit. A reduced example
compares `rec (?f x)` with `rec (g x)`. The scrutinee on the left waits
for a metavariable. Ordinary clause inversion finds no result heads.
Agda 2.8.0's conversion trace compares the arguments of rec and solves f.

When both heads are the same, check for a visible ordinary function
whose first split has zero branches and a defined datatype with zero
constructors. No assignment can reveal a body there. Use the existing
typed comparison of stuck applications, including its treatment of
irrelevant arguments. Stop inspecting the tree after 32 leading binders
and retain ordinary blocking for unsupported shapes. Keep the existing
guard against rewrite rules that prevent inversion.

The colocated [Agda example](../../agda-oxide/semantics/core/unify/unify_variance.agda)
checks inference under this eliminator. The executable regression also
rejects the identity map in place of g. In the existing empty-domain environment
test, the incompatible lookups now expose a mismatch between empty and
other at the evidence argument. Agda 2.8.0 reports UnequalTerms at
22:40 there. Pin the mismatch and keep the two unconstrained applications
as unsolved implicits. Four evaluation modes agree with
Agda on eleven acceptances and four rejections. A small client importing
the actual Cubical equivalence now checks in reference mode. See the
[process measurements](../bench/history/2026_12_17_empty_eliminators/README.md).
