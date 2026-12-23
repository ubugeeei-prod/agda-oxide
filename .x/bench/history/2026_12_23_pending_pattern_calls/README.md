# Keep checked calls through sparse pattern aliases

Release A (0a22790ea) and B (the [change](../../../decisions/3776_pending_pattern_calls.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.7725 and 1.7475 seconds
of user CPU. Maximum resident sizes were 203915264 and 204537856
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.2000
and 3.1950 seconds with peak resident sizes of 283492352 and 283394048 bytes.

A second series used the same order and workloads. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.6700 and 1.7225 seconds
with peak resident sizes of 203767808 and 204390400 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 3.2500 and 3.2425 seconds
with peak resident sizes of 284098560 and 283230208 bytes.

User CPU changed by -1.4% and 3.1% for Substitution, and by
-0.2% and -0.2% for Function-universe. These controls include
other activity on the host and establish no general speedup.

## Pisano periods

Run each release once on the unmodified agda-unimath root at
`6ccc9c784201eb7c07f0cdc4eb646d20c5d36817`.

```sh
dir=.x/fixtures/git/agda_unimath/src
rtk proxy env OCAMLRUNPARAM=b,o=25 /usr/bin/time -lp ag2o check \
  --jobs 1 --eval-mode reference --diagnostics compact --include "$dir" \
  "$dir/elementary-number-theory/pisano-periods.lagda.md"
```

| Build | Location | Wall seconds | User seconds | Peak RSS bytes | Instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| A | 177:9 | 81.25 | 55.27 | 3,289,055,232 | 469,517,561,691 |
| B | 190:11 | 70.74 | 40.55 | 856,604,672 | 355,068,572,689 |

Both runs exited with status 3 for exhausted resources. The lower
peak occurred on a longer prefix. These timings to different failures
do not measure a speedup for a complete check.
