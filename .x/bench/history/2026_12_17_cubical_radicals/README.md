# Checking Cubical quotient rings and radical ideals

The [additional roots](additions.txt) raise the cumulative lower bound from
[951](../2026_12_17_cubical_path_macros/checked.txt) to [954 of 1,257](checked.txt)
(75.89%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

All three roots now pass on f6f90f6f5 after the applied macro change in
FGIdeal. Quotient/Base checks 108 definitions, RadicalIdeal checks 202
and the Quotient entry point re-exports its dependencies with no new
definitions. This inventory counts source modules, including re-exports.

ZariskiLattice/Base still fails to infer an implicit argument at line
142. Its dependents remain outside this count.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
