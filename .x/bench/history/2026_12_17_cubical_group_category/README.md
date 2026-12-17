# The category of groups

The [additional roots](additions.txt) raise the cumulative lower bound from
[992](../2026_12_17_cubical_trivial_grading/checked.txt) to [993 of 1,257](checked.txt)
(79.00%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

On e7a895c49, Categories.Instances.Groups completed all 28 definitions
in each evaluator. The tests used the original sources without a budget
override. This is expensive. The four independent runs used 215–227 seconds
of user CPU each. These measurements include imports and do not isolate
the cost of the 28 local definitions. They do not establish a speedup
over Agda or a causal link to one change.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
