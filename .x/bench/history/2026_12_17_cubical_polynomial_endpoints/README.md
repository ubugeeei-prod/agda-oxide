# Polynomial list endpoints

The [additional roots](additions.txt) raise the cumulative lower bound from
[986](../2026_12_17_cubical_ordered_rings/checked.txt) to [987 of 1,257](checked.txt)
(78.52%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

[Decision 2369](../../../decisions/2369_interval_clause_endpoints.md)
introduced endpoint selection for a path defined by interval clauses.
This replay includes that change and the planner in 333e5a7b5.
All modes checked 92 local definitions. The dependent Properties
module requires a separate replay.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
