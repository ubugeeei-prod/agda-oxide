# Univariate polynomials represented by lists

The [additional root](additions.txt) raises the cumulative count from
[1,033](../2026_12_20_cubical_poly_zero/checked.txt) to
[1,034 of 1,257](checked.txt) (82.26%) on upstream Cubical
f92da774dd687f717fd0db4e095768e1b73c7a8f. Earlier entries keep their
original evidence. This does not change the pinned inventory.

Release 21dece50b checked 54 definitions of Poly1-1Poly in
[four fresh processes](integration.tsv) on the Apple M5 Pro with
the pinned compiler and the default 100 million steps per module.

    ag2o check --jobs 1 --eval-mode MODE --diagnostics compact --include . FILE

Agda 2.8.0 accepted the [same source](sources.sha256) from a separate
export with `--no-default-libraries -i .`.
