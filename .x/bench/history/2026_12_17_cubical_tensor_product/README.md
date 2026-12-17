# Cubical tensor products of abelian groups

The [additional roots](additions.txt) raise the cumulative lower bound from
[995](../2026_12_17_cubical_free_group_properties/checked.txt) to [996 of 1,257](checked.txt)
(79.24%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

All four evaluators checked all 146 definitions, including `⨂assocIso-ret`.
[Constructor pruning](../../../decisions/2380_constructor_pruning.md)
removed the first readback that exhausted the budget. A second one in
[obligation settlement](../../../decisions/2382_data_constructor_retries.md)
disappeared when retrying a constructor could supply no new information.
The measured release binary was ed1f39d9a with that settlement change,
before the concurrent path handler and face selection changes. No
dependent roots are credited here.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
