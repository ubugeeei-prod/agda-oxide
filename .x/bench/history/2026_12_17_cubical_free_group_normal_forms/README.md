# Cubical free group normal forms and rational exports

The [additional roots](additions.txt) raise the cumulative lower bound from
[1000](../2026_12_17_cubical_free_groupoid_exports/checked.txt) to [1003 of 1,257](checked.txt)
(79.79%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

Release eeed0fab7 includes [path sections](../../../decisions/2384_path_sections.md). The free group normal form module checked 136 definitions and the homotopy group properties module checked 15. The rational number entry module checked its imports with no local definitions.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
