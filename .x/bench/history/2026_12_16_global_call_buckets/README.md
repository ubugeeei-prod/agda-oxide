# Global call bucket distribution

[Decision 2316](../../../decisions/2316_global_call_buckets.md) changes
only the global cache index. Compare the release checker from 15ee6a045
with the anonymous record fix (pre2) against the same code plus the
index change (ca4). The machine was a shared Apple M5 Pro with pinned
OxCaml. Each invocation was a fresh process in Cubical f92da774.

Run `ag2o check --jobs 1 --diagnostics compact --include . FILE`
on Cubical/Algebra/Ring/Properties.agda and Cubical/Algebra/Group/GroupPath.agda.
For the timing comparison only, add `--max-steps 150000000` on
Cubical/Algebra/Ring/BigOps.agda to let both versions finish the same
131 definitions. Standard output matched on each workload.

At the default 100 million steps per module pre2 failed on the import
of Ring.Properties from BigOps. All four ca4 modes checked BigOps.
Additional reference checks at the default budget accepted Ring.Properties,
CommRing.Properties, CommAlgebra.Base, Algebra.Base, Ring.Ideal.Base
and Ring.Quotient under Cubical.Algebra.

Mean changes from the [first run](first.tsv) and [reverse order](repeat.tsv)
are shown separately. Wall time includes contention. No general speed
claim follows from these samples.

| Run | Root | Wall | User | Peak RSS | Instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| First | RingProperties | −0.50% | +0.76% | −4.22% | −0.49% |
| First | GroupPath | +9.21% | +3.73% | +2.60% | −3.42% |
| First | BigOps | +25.03% | +1.45% | −3.59% | −6.26% |
| Repeat | RingProperties | −2.95% | −0.20% | −4.32% | −0.37% |
| Repeat | GroupPath | −21.79% | −15.06% | +2.59% | −3.80% |
| Repeat | BigOps | −18.48% | −9.27% | −3.43% | −6.48% |
