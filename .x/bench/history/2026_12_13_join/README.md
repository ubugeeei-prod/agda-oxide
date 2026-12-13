# Join

The [constructor, composition and lambda changes](../../../decisions/1052_join.md)
let agx check HITs.Join.Properties (120 definitions) and HITs.Join
(the public entry point) on upstream Cubical f92da774.

Pass those paths in order to
`agx check --jobs 2 --diagnostics compact --eval-mode MODE --include ROOT`.
Reference, native, cached and projection produced identical output.
Each mode agreed with Agda 2.8.0 on five positive and seven negative
examples covering overloaded constructors, the mapped split and the
cube argument. All four modes reproduced the 171 accepted Cubical
v0.9 roots and 103 agda2hs roots from the
[package run](../2026_12_13_package_coverage_014ef8eb/README.md).

Agda 2.8.0 accepted an importer for the [508 paths](checked.txt)
using the [importer procedure](../2026_12_13_reflected_set/README.md)
with Checked285 and SHA-256
`ead195c0657e2f040d55788082ed687ac6157e887e56853a688e67f0410bd0bb`.
This uses ordinary type checking. Adding `--double-check` to a
separate run of the Ganea side lemma failed in the upstream dependency
Foundations.Prelude at line 588. The same lemma passed normally.

At 86bf2b6a a single reference run with `--jobs 8` reproduced all
[506 previous paths](../2026_12_13_loopspace/checked.txt) in order
in 454.28 s with peak RSS of 17,440,456,704 bytes. Removing the prefix
through the root directory from each success line gave SHA-256
`67184620117188192f9c93477fbd6a5fac1378448910b80e7c5fba32cb9869da`.

## Equal-output control

Repeat the [paired control](../2026_12_13_pushout_flattening/README.md#equal-output-control)
against 86bf2b6a. The output of HITs.FiniteMultiset.Properties and
HITs.S2.Base matched in all [eight pairs](pairs.csv). Median wall
time rose from 860 to 870 ms and user time stayed at 820 ms.
Median peak RSS rose from 130,809,856 to 130,834,432 bytes and
median retired instructions increased by 0.014% from 7.562 to
7.563 billion.
