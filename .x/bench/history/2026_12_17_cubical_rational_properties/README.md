# Cubical rational number properties

The [additional roots](additions.txt) raise the cumulative lower bound from
[998](../2026_12_17_cubical_free_groupoid_properties/checked.txt) to [999 of 1,257](checked.txt)
(79.47%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

The release checker at eeed0fab7 verified all 207 definitions of the properties module. The timings include its imports. The separate SigmaQ properties module exceeded the local monitoring limit and is excluded.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
