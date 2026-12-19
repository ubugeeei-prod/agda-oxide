# Polynomials in zero variables

The [new root](additions.txt) takes the cumulative upstream Cubical
ledger from [1,032](../2026_12_17_cubical_cw_resize/checked.txt) to
[1,033 of 1,257](checked.txt) (82.18%) at
f92da774dd687f717fd0db4e095768e1b73c7a8f. Earlier entries retain
their original evidence. The separate v0.9 inventory is unchanged.

The release build with the [constructor change](../../../decisions/2820_matrix_sections.md)
in 21dece50b checked 26 definitions of Poly0-A. Each [measurement](integration.tsv)
used a fresh process on the Apple M5 Pro with the pinned OxCaml toolchain
and the default 100 million steps per module.

    ag2o check --jobs 1 --eval-mode MODE --diagnostics compact --include . FILE

Agda 2.8.0 accepted the [same source](sources.sha256) in a separate
export with `--no-default-libraries -i .`.
