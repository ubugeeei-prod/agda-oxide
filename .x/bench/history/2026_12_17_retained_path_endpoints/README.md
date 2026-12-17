# Closing a path endpoint under a refined telescope

[Decision 2358](../../../decisions/2358_retained_path_endpoints.md)
compares the release checker on 2d8d4b471 (scup3) with the changed
endpoint reader (rl17b) on Apple M5 Pro and pinned OxCaml.

The [test](../../../../agda-oxide/semantics/elab/clauses/clauses_proof_elimination_test.ml)
applies a named function producing a binary tree at a path boundary.
[Minimum successful budgets](steps.tsv) come from a binary search on
`ag2o check --max-steps N --eval-mode MODE Demo.agda` with a fresh
process at each budget. The next lower budget exhausted resources.
All four modes agree. At depths 2, 6, 10 and 12 the costs change from
538, 2,680, 11,479 and 36,115 to 538, 3,196, 5,399 and 5,499 steps.
Preserving the call costs 516 more steps at depth six.

[Controls](controls.tsv) use the Cubical checkout at
f92da774dd687f717fd0db4e095768e1b73c7a8f, one process per row and
`ag2o check --jobs 1 --include . --diagnostics compact FILE`.
The paths under `Cubical/ZCohomology/` are `RingStructure/CupProduct.agda`
and `Groups/Wedge.agda`. Each build ran twice with identical output.
On CupProduct mean wall time moved −21.32%, user time −15.81%,
peak RSS −0.05% and instructions −0.24%. On Wedge the corresponding
changes were +6.12%, +5.44%, −0.53% and −3.37%. Other builds overlapped
both series. Wedge alone ranged from 13.86 to 20.43 seconds on the
baseline, so the elapsed times do not establish a general speedup.

RingLaws still exceeded the local memory guard. SphereProduct and
S2wedgeS4 exhausted their step budgets. This change claims no new root.
