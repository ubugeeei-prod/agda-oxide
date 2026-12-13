# Termination checking of group equivalences

Take the first 135 lines of Cubical f92da774
`Cubical/Algebra/Group/GroupPath.agda` through the definition of
`InducedGroupEquivFromPres·`. Rename the module to `group_equiv`
and use `--safe --cubical --no-import-sorts -WnoUnsupportedIndexedMatch
--guardedness --lossy-unification`.

On Apple Silicon, run `/usr/bin/time -lp ag2o check --jobs 1
--diagnostics compact --include ROOT group_equiv.agda` in reference
mode. Compare e4e29710 with the [termination change](../../../decisions/1120_termination_datatype_results.md).
After one warmup each, [three alternating pairs](pairs.csv) returned
identical output for all 109 definitions. The table gives medians.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| e4e29710 | 15.23 | 14.93 | 1,519,714,304 | 157,746,423,676 |
| Stop at datatype results | 13.88 | 13.53 | 1,404,010,496 | 142,447,076,510 |

## Remaining work

The full module still exhausts the default budget. A separate
diagnostic run with 200 million steps reached uaCompGroupEquiv
and exhausted that budget too. No limit was changed in the checker.
No prefix counts toward library coverage.

Earlier trials reclosed a dependent transport family by substituting
its captures or applying a closure to them. Both exhausted the budget
earlier in the second construction. Disabling retained calls during
readback also exhausted the budget and increased instructions from
approximately 214 to 309 billion on the unsuccessful runs. Reusing a
single costly solution while settling obligations did not suffice to
check the second path. These trials are excluded.
