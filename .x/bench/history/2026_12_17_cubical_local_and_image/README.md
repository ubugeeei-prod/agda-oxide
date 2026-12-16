# Checking local rings and image quotients in Cubical

The [additional roots](additions.txt) raise the cumulative lower bound from
[954](../2026_12_17_cubical_radicals/checked.txt) to [956 of 1,257](checked.txt)
(76.05%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

The f6f90f6f5 release checker accepted LocalRing with 172 definitions
and Quotient/ImageQuotient with 112 definitions in each mode.
The latter depends on the newly checked quotient ring API. Each root ran
independently. These times include loading and checking imports with
other checks running concurrently.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
