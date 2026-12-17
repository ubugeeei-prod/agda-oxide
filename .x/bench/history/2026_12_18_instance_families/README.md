# Keeping instance candidates for open families

Release builds `combinedGlue` (095174942) and `families` checked the
[same four agda-prelude roots](../2026_12_18_local_functor/README.md)
in fresh processes using the manifest source directory, one job, compact
diagnostics and reference evaluation. The complete outputs matched.

The [first run](controls.tsv) and [repeat](repeat.tsv) used ABBA order.
User CPU was 0.35–0.36 seconds before and 0.35–0.37 after. The first
changed process took 1.07 seconds of wall time. The remaining seven took
0.37–0.39 seconds. Peak RSS reached 55,967,744 bytes before and
56,049,664 after. This sample does not establish a speed difference.
