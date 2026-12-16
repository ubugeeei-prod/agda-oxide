# Checking direct products, rings and finite vectors

The [additional roots](additions.txt) raise the cumulative lower bound from
[872](../2026_12_16_ring_ideals/checked.txt) to [875 of 1,257](checked.txt)
(69.61%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

With the [evaluator change](../../../decisions/2305_resumed_spines.md) in
e47c120c7, CommRing.DirectProd checks 31 definitions, Categories.Instances.Rings
checks 9 and Module.Instances.FinVec checks 34. The direct product module
does not require the outstanding path equality in CommRing.Properties.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
