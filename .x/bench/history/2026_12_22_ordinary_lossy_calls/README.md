# Reuse completed calls in ordinary lossy equations

At `338aa3e8a`, TypeTopology's UniversalPropertyOfPatch ran
out of steps in ϟ. A diagnostic run spent 47,346,754 steps
within one equation involving 𝒻⁻₀. The new release checked
1,403 definitions in each of the four evaluators. Reference
took 13.93 s wall and 12.91 s user CPU with 291,913,728
bytes peak RSS. The unchanged project passed Agda 2.8.0 in
20.08 s wall with cached imports. LatticeOfCompactOpens-Duality
still exceeds the default budget.

Lint, 2,520 named cases and 30 module system HIR comparisons
passed. The scope test now checks both ordinary and cubical
lossy conversion, including changes to inputs, images and
binder levels, capacity and scope exit.

The [ABBA controls](controls.tsv) compare release builds
`tt404n` and `tt405n` using reference evaluation, one job,
compact diagnostics, default limits and `OCAMLRUNPARAM=o=25`.
All outputs matched.

| Control | Mean user s before | Mean user s after | Retired instructions | Peak RSS change in bytes |
| --- | ---: | ---: | ---: | ---: |
| Substitution | 1.745 | 1.745 | −0.13% | −32,768 |
| Function-universe | 3.250 | 3.255 | −0.03% | +32,768 |
| Bases | 2.780 | 2.760 | −0.02% | +32,768 |
| PatchIsStone | 9.670 | 9.585 | −0.83% | +147,456 |
