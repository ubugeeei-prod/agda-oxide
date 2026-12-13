# Dependent paths and the two-sphere

The [transport and inference changes](../../../decisions/1054_two_sphere.md)
let agx check HITs.S2.Properties (21 definitions) and HITs.S2 (the
public entry point) on upstream Cubical f92da774. Pass the paths
in that order to
`agx check --jobs 2 --diagnostics compact --eval-mode MODE --include ROOT`.
Reference, native, cached and projection produced identical output.

Each mode agreed with Agda 2.8.0 on two positive and two negative
examples of dependent transport and cube inference, as well as the
[previous eleven regressions](../2026_12_13_suspension/README.md).
All four modes reproduced the 171 accepted Cubical v0.9 roots and
103 agda2hs roots from the [package run](../2026_12_13_package_coverage_014ef8eb/README.md).

Agda 2.8.0 accepted the [512 paths](checked.txt) using the
[importer procedure](../2026_12_13_reflected_set/README.md)
with Checked300 and SHA-256
`1f6c87b725b564e7f71338761fe10c088fed49f18816243670b964c7962a6b1d`.

Homotopy.Hopf, HITs.Sn.Properties and HITs.RPn.Base now reach
HITs.Wedge.Properties at line 387. None counts as a success.

## Whole-list replays at 41063155

A single reference run with `--jobs 8` reproduced the
[previous 510 paths](../2026_12_13_suspension/checked.txt) in order
in 691.53 s with peak RSS of 17,793,941,504 bytes. Removing the
prefix through the root directory from each success line gave
SHA-256
`a4086922b9532db6dd84e67e0beba1cf3e418aba07c027503727571911643c30`.
Concurrent standard library and focused runs shared this host.

All four modes also checked all 1,187 pinned standard library v2.4
roots following the [two-batch procedure](../2026_12_13_package_coverage_b15d08d6/README.md#evaluator-batches).
Both streams matched the earlier run. The stdout SHA-256 was
`fa0c5a0b2074d30745f7076dd939740a55e10faa389f9e3cbabd2998a0505d61`
and the warning stream SHA-256 was
`5ecd02bb52d0017b7471027b0c97387f484ba70059d3b53500230f2cb1865113`.

## Equal-output control

Repeat the [paired control](../2026_12_13_pushout_flattening/README.md#equal-output-control)
against 41063155 with the two-sphere patch before integrating the
independent Glue optimization at 4c46eb65.
The output of HITs.FiniteMultiset.Properties and
HITs.S2.Base matched in all [eight pairs](pairs.csv). Median wall
time rose from 885 to 900 ms and user time rose from 850 to 860 ms.
Median peak RSS fell from 130,965,504 to 130,777,088 bytes.
Median retired instructions increased by 0.61% from 7.571 to
7.617 billion. The whole-list replay overlapped the first pairs.
