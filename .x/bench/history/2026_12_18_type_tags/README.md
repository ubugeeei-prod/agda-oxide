# Compare tags containing distinct type constructors

The [Calf controls](../2026_12_17_guarded_proofs/README.md) compare
pinned release builds at 54e827f87 (decoder) and the type comparison
change (tagged). Each ABBA group checked identical output.

The [first group](controls.tsv) took 0.48 and 0.50 seconds before,
1.25 and 0.50 after. The [repeat](repeat.tsv) took 0.51 seconds twice
before, 0.49 and 0.50 after. Peak RSS across both groups rose from
89,473,024 bytes to 90,816,512. The first candidate took longer.
