# Bounded conaturals

[Projected with-branches](../../../decisions/1039_projected_with_endpoints.md)
add Codata.Conat.Bounded (90 definitions) and Codata.Everything (an
importer) to the [previous 477](../2026_12_13_recursive_fin/README.md).
Run `agx check --jobs 2 --diagnostics compact --eval-mode MODE --include ROOT`
on those two paths under Cubical f92da774. Reference, native, cached
and projection exited successfully with byte-identical stdout. Agda
2.8.0 checked all [479 paths](checked.txt) with the
[importer procedure](../2026_12_13_reflected_set/README.md) using
Checked207 and SHA-256
`804e8ac23c5f1570eea1f29bd4cf202b2fe6361af7dc3df734af132ca27ace8a`.

On 20 reduced variants all four evaluators agreed with Agda on seven
successes and 13 rejections. The regression tests exercise computation
at a generic point, wrong left and right recursive calls, missing
coverage, lost guardedness and a wrong sibling projection.

Use the [paired procedure](../2026_12_13_applied_fields/README.md#equal-output-control)
on Codata.Conat.Properties and Data.Fin.Recursive.Properties. Both builds
printed 86 and 81 definitions with identical stdout. Against a9045440,
[eight pairs](pairs.csv) gave equal median wall and user times of 910
and 880 ms. Median peak RSS moved from 95,207,424 to 95,059,968 bytes
and median instructions fell 0.26%. Other checks ran concurrently.
