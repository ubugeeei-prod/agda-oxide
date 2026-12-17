# Splitting under independent exposed faces

The [additional roots](additions.txt) raise the cumulative lower bound from
[980](../2026_12_17_cubical_suspension_map/checked.txt) to [981 of 1,257](checked.txt)
(78.04%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

[Decision 2364](../../../decisions/2364_exposed_path_faces.md) lets a
function path and a constructor field expose distinct coordinates.
Whitehead previously failed on a nested join pattern at line 505.
All four checks now accept the original 125 definitions. An isolated
pair example also checks at 300 steps, with a resource failure at 299.

[Controls](controls.tsv) compare the release build at 010394705
(ten17w) and the split change (pair18p) in ABBA order with identical
stdout. For HITs.Torus.Base and HITs.Susp.Properties respectively,
elapsed means rose 14.21% and 40.47%, user CPU rose 4.04% and 2.48%,
maximum RSS changed −0.23% and −0.03% and retired instructions changed
−0.58% and +0.09%. Concurrent builds shared the machine. These two
samples per build show slower elapsed times without isolating a cause.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
