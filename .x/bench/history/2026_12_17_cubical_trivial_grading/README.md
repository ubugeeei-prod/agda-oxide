# Addition under a trivial grading

The [additional roots](additions.txt) raise the cumulative lower bound from
[991](../2026_12_17_projected_calls/checked.txt) to [992 of 1,257](checked.txt)
(78.92%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

[Decision 2376](../../../decisions/2376_projected_calls.md) also applies
to the path through a dependent pair at line 64 of TrivialGradedRing.
Before the change, checking stopped at 64:76 with an unsolved argument
of addition associativity. With e7a895c49 all modes checked the same
70 definitions. The subsequent [Join repair](../../../decisions/2378_ordinary_interval_arguments.md)
restored a previously counted module and adds no entry here.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
