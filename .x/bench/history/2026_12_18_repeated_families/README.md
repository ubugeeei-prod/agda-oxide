# Compare lambdas inside repeated rewrite arguments

The [Calf controls](../2026_12_17_guarded_proofs/README.md) compare
release builds of 31731b779 (pair) and the comparison change (lam).
Each ABBA group checked identical output.

The [first group](controls.tsv) took 0.49 and 0.48 seconds before,
1.35 and 0.48 after. The first candidate run was slower.
The [repeat](repeat.tsv) took 0.48 and 0.47 seconds before, 0.47 twice
after. Peak RSS across both groups rose from 89,194,496 to 89,243,648
bytes. These inputs measure overhead on existing successes.
