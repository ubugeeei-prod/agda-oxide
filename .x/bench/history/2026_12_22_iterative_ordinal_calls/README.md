# Preserve calls in the iterative ordinal construction

At `1f24a5b68` TypeTopology's Iterative.Ordinals
exhausted the normal budget after 8.98 s. A diagnostic
run spent 98,695,681 steps in one equation comparing
the two forms of membership at line 982. Both projections
already exposed the same constructor. Comparing the input
pairs first forced proofs of embedding as well.

Comparing the selected constructors got past membership.
The next run spent 45.58 s and 4,177,051,648 bytes peak RSS
before exhausting the budget in inferred local types.
Keeping calls in the exposed function type reached a local
lambda. Keeping both indices of its codomain reached
pruning, where a sample after 62 s showed repeated walks
over the expanded right side. We stopped that trial at
121 s. The last change retains calls when the same map
occurs in the input and the last relation index.

The release checked 399 definitions in all four modes.
Reference took 10.46 s wall and 10.33 s user CPU with
452,739,072 bytes peak RSS. Agda 2.8.0 checked the same
source with cached imports in 5.19 s. Lint, 2,524 named
cases and 30 module system HIR comparisons passed.

Two small positive cases use an inferred predicate and
a lambda proving it pointwise. Both exhausted 10,000 steps
before the change and passed with that limit afterward.
A wrong free variable and two attempts to recover a record
label ignored by the predicate still fail, in agreement
with Agda using `--double-check`. Retaining the predicate
itself made both label tests pass incorrectly in a discarded
trial. The tests also cover mismatching selected fields
and a readback depth limit outside completed declarations.

The [ABBA controls](controls.tsv) compare releases `tt406n`
and `tt415n` with reference evaluation, one job, compact
diagnostics, default limits and `OCAMLRUNPARAM=o=25`.
All outputs matched. User CPU for the last two cases was below
timer resolution. Bases used 0.015 s more user CPU and
PatchIsStone used about one extra MB at peak.

| Control | Mean user s before | Mean user s after | Retired instructions | Peak RSS change in bytes |
| --- | ---: | ---: | ---: | ---: |
| Substitution | 1.785 | 1.765 | -0.35% | -524,288 |
| Function-universe | 3.295 | 3.255 | -0.03% | -704,512 |
| Bases | 2.765 | 2.780 | -0.04% | -802,816 |
| PatchIsStone | 9.565 | 9.545 | +0.04% | +1,015,808 |
| Predicate | 0.000 | 0.000 | -4.74% | -1,802,240 |
| Pointwise proof | 0.000 | 0.000 | -5.48% | -2,195,456 |
