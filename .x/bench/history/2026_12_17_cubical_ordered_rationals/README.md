# Cubical ordered commutative ring of rationals

The [additional roots](additions.txt) raise the cumulative lower bound from
[1013](../2026_12_17_cubical_cw_base/checked.txt) to [1014 of 1,257](checked.txt)
(80.67%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

Release a1495a202 checked all 25 definitions. This completes the nine files reached by the [named where change](../../../decisions/2386_named_where_uses.md), including Data.Rationals.Order and its seven order instances.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
