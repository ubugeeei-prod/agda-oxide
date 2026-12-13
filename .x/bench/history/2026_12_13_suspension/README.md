# Suspension

The [suspension checks](../../../decisions/1053_suspension.md)
add HITs.Susp.Properties (81 definitions) and HITs.Susp (the
public entry point) on upstream Cubical f92da774. Pass both
paths in that order to
`agx check --jobs 2 --diagnostics compact --eval-mode MODE --include ROOT`.
Reference, native, cached and projection produced identical output.

Each mode agreed with Agda 2.8.0 on three positive and eight negative
examples covering the split over a composition, a variable inside
a projected clause head and the two vertices of a constant edge.
All four modes reproduced the 171 accepted Cubical v0.9 roots and
103 agda2hs roots from the [package run](../2026_12_13_package_coverage_014ef8eb/README.md).

Agda 2.8.0 accepted an importer for the [510 paths](checked.txt)
using the [importer procedure](../2026_12_13_reflected_set/README.md)
with Checked293 and SHA-256
`80c87ce27074ca700dc3a1221ed70811636894f0e6d62563e9f6e4cf6df4c977`.

At 0c1614ac a single reference run with `--jobs 8` reproduced the
[previous 508 paths](../2026_12_13_join/checked.txt) in order in
467.56 s with peak RSS of 17,950,277,632 bytes. Removing the prefix
through the root directory from each success line gave SHA-256
`95aa85634fa5907f820ae55b9450c453a626628d3dfca6311bc16f40b074092d`.

Homotopy.Connected now reaches HITs.Wedge.Properties at line 387.
Homotopy.Hopf reaches HITs.S2.Properties at line 122. Both are
still rejected.

## Equal-output control

Repeat the [paired control](../2026_12_13_pushout_flattening/README.md#equal-output-control)
against 0c1614ac. The output of HITs.FiniteMultiset.Properties and
HITs.S2.Base matched in all [eight pairs](pairs.csv). Median wall
time stayed at 865 ms and user time fell from 830 to 825 ms.
Median peak RSS fell from 130,867,200 to 130,859,008 bytes.
Median retired instructions increased by 0.013% from 7.562 to
7.563 billion.
