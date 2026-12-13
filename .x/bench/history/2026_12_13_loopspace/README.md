# Loop spaces and integer cohomology

The [pointwise composition rule](../../../decisions/1051_path_composition.md)
adds two roots to the [previous 504](../2026_12_13_truncation/README.md)
on upstream Cubical f92da774.

| Root | Definitions |
| --- | ---: |
| Homotopy.Loopspace | 87 |
| ZCohomology.Base | 6 |

Pass the paths in that order to
`agx check --jobs 2 --diagnostics compact --eval-mode MODE --include ROOT`.
The reference, native, cached and projection modes gave identical output.
They also agreed with Agda 2.8.0 on three positive and five negative
examples of composition and reversal. All four modes reproduced the
171 accepted Cubical v0.9 roots and 103 agda2hs roots from the
[package run](../2026_12_13_package_coverage_014ef8eb/README.md).

Agda 2.8.0 checked the [506 paths](checked.txt) using the
[importer procedure](../2026_12_13_reflected_set/README.md) with
Checked275 and SHA-256
`de76c53a4c41423e0d9f0aa644accb035ad48fecf46fda831caf0edd82161cec`.

At 6e7a8d36 a single reference run with `--jobs 8` reproduced all
504 previous paths in order in 538.27 s. Peak RSS was 22,213,263,360
bytes. Removing the prefix through the root directory from each
success line gave SHA-256
`0ac749046495259f95c648959fd283519daeab7726ec7421f9c01366f25ccdac`.

## Equal-output control

Repeat the [paired control](../2026_12_13_pushout_flattening/README.md#equal-output-control)
against 93948573. The output of HITs.FiniteMultiset.Properties
and HITs.S2.Base matched in all [eight pairs](pairs.csv). Median
wall time rose from 865 to 875 ms and user time stayed at 830 ms.
Median peak RSS fell from 130,875,392 to 130,818,048 bytes. Median
retired instructions increased by 1.22% from 7.470 to 7.562 billion.
