# Cubical CW structure on the unit type

The [additional roots](additions.txt) raise the cumulative lower bound from
[1026](../2026_12_17_cubical_cw_properties/checked.txt) to [1027 of 1,257](checked.txt)
(81.70%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

Release 65f3139e0 checked the 31 definitions of
`Cubical.CW.Instances.Unit` with identical verdicts and counts in
reference, cached, native and projection modes.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
