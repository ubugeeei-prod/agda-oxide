# 2823. Compare direct and applied composition images

One recursor in the successor case of the induced homomorphism
returns a function applied to a constructor. The other returns a
value directly. Comparing their argument lists cannot establish
equality because they use different motives.

Use the [composition reconstruction](2822_applied_hit_motives.md)
on both sides when the same rigid split ends in a point and an
hcomp respectively. Allow fields in that point. Pass the original
point to the composed function, retaining its transport. In a trial,
compare level, carrier, extent, restricted systems and base. Roll back
on any delayed or failed comparison.

The [finite model](../../agda-oxide/semantics/core/unify/unify_split.agda)
shows agreement for a base and two walls after transport. It assumes
their values and does not prove the evaluator implements transport.
The executable cases agree with Agda 2.8.0 on equal and different loops
in all four modes. See the
[control](../bench/history/2026_12_20_mixed_hit_compositions/README.md).

The module inventory in CI run 50509743236 caught the missing
colocated test after extraction. The new test swaps point and witness
and checks the complete application under the captured map. All 360
unification cases passed locally.
