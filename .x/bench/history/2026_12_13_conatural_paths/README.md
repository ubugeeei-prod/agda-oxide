# Guarded paths and local motives

[Guarded recursion and local inference](../../../decisions/1033_guarded_paths.md)
add Codata.Conat.Properties (86 definitions) and its umbrella to the
[previous 465](../2026_12_13_nested_eta_fields/README.md). The third [individual check](targets.tsv)
still stops at Fin.Recursive.Properties line 49. Agda 2.8.0 checked
the [467 roots](checked.txt) at f92da774 using the
[importer procedure](../2026_12_13_reflected_set/README.md) with
Checked171 and SHA-256
`4bd7b1ba2cff041fca789ec108b4f5de7a2ebe8e8e5af47795addd90f418c264`.

Use the [paired procedure](../2026_12_13_applied_fields/README.md#equal-output-control)
with Codata.Conat.Base and Functions.Morphism. Both builds
printed 15 and 10 definitions with identical output. Against 762538e0
across [eight pairs](pairs.csv), median wall and user time stayed at
350 and 330 ms. Median peak RSS moved from 67,977,216 to 67,911,680
bytes. Other checks ran concurrently.
