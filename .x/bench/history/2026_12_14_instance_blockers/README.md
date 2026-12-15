# Projected families and instance blockers

[Decision 1171](../../../decisions/1171_instance_blockers.md) completes
`Cubical/Homotopy/EilenbergMacLane/GroupStructure.agda` at f92da774.
Ag2O checked **78 definitions** at the default limits in 32.44 s with
2,248,704,000 peak resident bytes. The integrated build checked the
same count in 43.59 s with 2,260,074,496 peak resident bytes. Agda
2.8.0 accepted the original module normally. Its additional
`--double-check` pass stopped in `Prelude.agda` at 588:39 with
`ShouldBePath`.

For the isolated builds use dea0778a with the core and elaboration
sources at b2a85b9a and the pinned OxCaml compiler on Apple Silicon.
Run `ag2o check --jobs 1 --diagnostics compact --include ROOT ROOT/Cubical/Homotopy/EilenbergMacLane/GroupStructure.agda`.
The baseline stopped at the local abstract signature at 456:5. Keeping
the family alone exhausted the shared 100 million steps.

For an equal-output cost comparison only, run both variants with
`--max-steps 145000000` under `/usr/bin/time -lp`. Both printed the
same 78-definition result. The following single pair includes import
and startup costs. Other verification ran concurrently.

| Variant | Wall s | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| Keep family | 64.20 | 51.12 | 2,415,083,520 | 408,731,792,207 |
| Also defer blockers | 51.04 | 40.89 | 2,249,064,448 | 324,973,545,200 |

Deferring blocker discovery reduced retired instructions by 20.49%
and peak RSS by 6.87% in this pair. Only the default-limit checks
count towards coverage.

## Correctness checks

Agda 2.8.0 with `--double-check` and Ag2O in reference, native,
projection and cached modes agreed on 23 small examples. Twelve
checked and eleven failed. They include projected functions with
and without trailing hidden arguments, incorrect indices and
endpoints, missing inference permission, an unsolved body, two
candidate orders, competing instances and an impossible search.
A 500-step limit on the two-branch instance example gave a resource
error. A local mutation that skipped replay on the first assignment to
an older meta failed the three-branch test on its first candidate
order. The existing postponed-equation test also caught it.

## Equal-output controls at default limits

Compare the isolated baseline with both changes using
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact FILE`.
Warm each binary once. Then run seven pairs, changed first on odd
pairs. Each pair produced identical output. Agda 2.8.0 checked all
three sources with `--double-check`.

* [projected.agda](projected.csv) uses the projected family example in
  [the pragma tests](../../../../agda-oxide/semantics/elab/declarations/pragmas_test.ml)
  with its options in module `projected`. Keep the imports, `P`, `F`
  and `plus` once. Repeat the abstract block with suffixes 0 through
  239 on `s`. Write `plus {p} {n}` in the signature and use
  `s f _ = fst f zero` for 243 definitions.
* [replay.agda](replay.csv) uses the first case in
  [the instance tests](../../../../agda-oxide/semantics/elab/constraints/instances_test.ml)
  in module `replay` with `--safe`, `cz` before `cs`, and
  `F (suc zero) = Bool`. Repeat only the signature and definition of
  `test` with suffixes 0 through 239 for 247 definitions.
* [candidates.agda](candidates.csv) is the same in module `candidates`
  with the two successor clauses replaced by `F (suc _) = Bool`.
  This allows inversion to select the index before the search.

| Input | Build | Median wall s | Median user s | Median peak RSS bytes | Median instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Projected | Baseline | 0.03 | 0.02 | 22,331,392 | 304,714,499 |
| Projected | Changed | 0.03 | 0.02 | 22,364,160 | 305,495,112 |
| Replay | Baseline | 0.02 | 0.01 | 16,515,072 | 93,968,988 |
| Replay | Changed | 0.02 | 0.01 | 16,580,608 | 94,715,257 |
| Candidates | Baseline | 0.01 | 0.00 | 16,039,936 | 90,870,047 |
| Candidates | Changed | 0.01 | 0.00 | 15,990,784 | 90,670,134 |

Median instructions rose by 0.26% for projected calls and 0.79% for
replayed searches. They fell by 0.22% for the two-branch control.
Median peak RSS increased by at most 64 KiB. Wall and user medians
were unchanged at timer precision.
