# Defer recursive constants under a constructor

Both release builds ran the [agda-core controls](../2026_12_18_mutual_proofs/README.md)
with identical output for every run. Compare fcb5fd8c8 (mergedsyn)
with the projection exclusion (outer).

The [first group](controls.tsv) took 1.33 seconds twice before and
1.32 and 1.31 after. The [repeat](repeat.tsv) took 1.32 and 1.33
seconds before and 1.32 twice after. Peak RSS across both groups
was 87,769,088 and 87,638,016 bytes respectively. This measures
overhead, with no claim of a speedup.
