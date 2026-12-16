# Checking ring ideals, kernels and quotients

The [additional roots](additions.txt) raise the cumulative lower bound from
[868](../2026_12_16_resumed_spines/checked.txt) to [872 of 1,257](checked.txt)
(69.37%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

The checker with [resumed spines](../../../decisions/2305_resumed_spines.md)
at e47c120c7 checks 77 definitions in Ideal.Base, 46 in Kernel and 270 in
Quotient. Ideal imports its dependencies and adds no definitions.
Ideal.SurjectiveImage still exceeds the step budget at Ring.Properties
line 320. It is excluded from this count.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
