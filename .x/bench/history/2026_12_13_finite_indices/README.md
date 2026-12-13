# Finite indices and abelianization

Of [16 targets](targets.tsv), ten passed after the
[projection and interval changes](../../../decisions/1029_finite_indices.md).
Exit 1 records typing failures at Data.Int.Properties line 1195 and
Data.Sequence.Properties line 82. Exit 3 records budget exhaustion in
Fin.Arithmetic, Fin.LehmerCode and AbelianizationAsCoeq. No limits changed.

All [423 roots](checked.txt) passed together with three workers, including the [previous 413](../2026_12_13_projected_paths/README.md).
Agda 2.8.0 checked the same upstream f92da774 set using the
[importer procedure](../2026_12_13_reflected_set/README.md) with
Checked147 and SHA-256
`e2fdc9bf25ec269e3337adec07a12cde3feb8ba50f89bc6267bc9d5976d3b9e7`.
The ten additions in sorted order printed 168, 0, 266, 38, 20, 0, 23,
0, 15 and 16 definitions in individual agx checks. Four modes agreed
on five reduced examples and on the 171 pinned Cubical and 103 agda2hs
successes. The mode comparison on the full ten was stopped during
the first pass.

Use the [paired procedure](../2026_12_13_applied_fields/README.md#equal-output-control)
on HITs.FiniteMultiset.Properties and HITs.AssocList.Base.
Both builds printed 52 and 10 definitions with identical stdout.
Against 52de7c88 across [eight pairs](pairs.csv), median wall time
changed from 840 to 855 ms, user time from 805 to 815 ms and peak
RSS from 123,207,680 to 122,691,584 bytes. Other checks ran concurrently.
