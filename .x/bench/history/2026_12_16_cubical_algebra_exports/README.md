# Checking ring products and algebra exports

The [additional roots](additions.txt) raise the cumulative lower bound from
[877](../2026_12_16_commutative_paths/checked.txt) to [881 of 1,257](checked.txt)
(70.09%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

The first two roots use 64053d2db plus the
[universe composition fix](../../../decisions/2309_universe_walls.md)
in c8d031480, before the concurrent usage warning scan update.
CommRing.Instances.Int checks 10 definitions and CommRing.FiberedProduct
checks 119. CommRing.Instances.Unit still fails at line 37.

The [record export fix](../../../decisions/2310_record_exports.md)
in 021553823 allows Algebra.Base to check 537 definitions and
Algebra.Properties to check 143. These two roots use that build.
The four modes agree on each count.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
