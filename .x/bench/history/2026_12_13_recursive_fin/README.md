# Recursive finite indices

[Local paths and with-expressions](../../../decisions/1036_recursive_fin.md)
add Data.Fin.Recursive.Properties (81 definitions) and its umbrella
to the [previous 475](../2026_12_13_circle_composition/README.md). The other two
[individual checks](targets.tsv) stop at Codata.Conat.Bounded line 129.
Agda 2.8.0 checked the [477 paths](checked.txt) at f92da774 using the
[importer procedure](../2026_12_13_reflected_set/README.md) with
Checked186 and SHA-256
`07a198edb75b441b1f1bd5b208d877380504b4a2cf95f52e78af45fc08aab129`.

Use the [paired procedure](../2026_12_13_applied_fields/README.md#equal-output-control)
with HITs.FiniteMultiset.Properties and Data.Fin.Recursive.Base.
Both builds printed 52 and 7 definitions with identical output.
Against c4fa8e16 across [eight pairs](pairs.csv), median wall and user
time rose from 795 and 765 ms to 820 and 775 ms. Median peak RSS
moved from 114,008,064 to 113,786,880 bytes. Median instruction count
rose by 0.015%. Other checks ran concurrently.
