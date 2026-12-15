# Splitting before a forced index

The [checked inventory](checked.txt) adds two original files to
the [previous 790](../2026_12_14_poset_patterns/checked.txt), giving at least
792 of 1,257 (63.01%). Agda 2.8.0 accepted both with the package
flags. Ag2O checked them under all four evaluation modes at default limits.

Compare native `e55ef9fa` with [decision 1219](../../../decisions/1219_forced_index.md)
on arm64 macOS, OxCaml 5.4.0+ox and Cubical `f92da774`. Each sample ran
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact --include "$cubical" "$file"`
in a fresh process. Output matched byte for byte on each control.

- Base checks all 17 definitions of `Cubical.Data.FinWeak.Base`.
- Repeated checks 403 definitions. Define `Fin` with `here` and `next`
  as in the first [source test](../../../../agda-oxide/semantics/elab/clauses/clauses_test.ml).
  Repeat the three-clause function 200 times with fresh names and a
  closed proof `test : f (next (here {zero})) ≡ suc (suc zero)` by
  reflexivity for each copy. Agda 2.8.0 also checked this workload.

| Control | Version | Wall s | User s | Max RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Base | Original | 0.43 | 0.41 | 75186176 | 3572216437 |
| Base | Changed | 0.43 | 0.41 | 75202560 | 3562106745 |
| Base | Changed | 0.43 | 0.41 | 75251712 | 3559764124 |
| Base | Original | 0.43 | 0.41 | 75661312 | 3559590877 |
| Base | Original | 0.42 | 0.40 | 75251712 | 3559075849 |
| Base | Changed | 0.43 | 0.41 | 75251712 | 3560436596 |
| Repeated | Original | 0.02 | 0.01 | 20905984 | 215102705 |
| Repeated | Changed | 0.02 | 0.01 | 20594688 | 187741842 |
| Repeated | Changed | 0.02 | 0.01 | 20594688 | 187763737 |
| Repeated | Original | 0.02 | 0.01 | 20905984 | 214731050 |
| Repeated | Original | 0.02 | 0.01 | 20905984 | 214569418 |
| Repeated | Changed | 0.02 | 0.01 | 20594688 | 187760754 |

Median instructions increased 0.024% on Base and decreased 12.56%
on Repeated. Median elapsed times were unchanged at this resolution.

`Cubical.Data.FinWeak.Properties` and its re-export `Cubical.Data.FinWeak`
previously failed at line 49 of Properties. Both now pass, checking
15 and zero local definitions respectively. These results are excluded
from the timing comparison. On 14 small examples the checker agreed with
Agda 2.8.0 under `--no-libraries --double-check` on six acceptances and
eight rejections. Five of those acceptances were previously rejected.
The erased-input control failed in both checkers with different diagnostics.
