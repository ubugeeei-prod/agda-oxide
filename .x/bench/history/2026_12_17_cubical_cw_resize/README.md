# Cubical resizing of CW complexes

The [additional roots](additions.txt) raise the cumulative lower bound from
[1031](../2026_12_17_cubical_bouquet/checked.txt) to [1032 of 1,257](checked.txt)
(82.10%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

Release 055272503 checked the 31 definitions in
`Cubical.Homotopy.Serre.LastMinuteLemmas.CWResize` in reference,
cached, native and projection modes. This measurement does not
include FinLemmas, which still runs out of checking steps in
Categories.Instances.Groups in the combined import context.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
