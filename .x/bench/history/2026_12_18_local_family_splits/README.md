# Retrying splits on postponed local families

The release builds `families` (522f7a703) and `siblings` checked the
[same four agda-prelude controls](../2026_12_18_local_functor/README.md)
in fresh single-job reference processes. Compact output matched exactly.

The [first run](controls.tsv) and [repeat](repeat.tsv) used ABBA order.
User CPU time was 0.35–0.36 seconds before and 0.35–0.37 after. The
first changed run took 1.26 seconds of wall time. The other seven took
0.37–0.38 seconds. Peak RSS was 55,869,440 bytes before and 56,049,664
after. These measurements do not establish a speed improvement.
