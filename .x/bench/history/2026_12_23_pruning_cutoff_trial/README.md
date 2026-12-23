# Measure the cost of stopping optional pruning early

Release A (274fc787f) and B (the [unmerged trial](../../../decisions/3777_pruning_cutoff_trial.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.4925 and 1.5825 seconds
of user CPU. Maximum resident sizes were 204685312 and 204554240
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.1975
and 3.1925 seconds with peak resident sizes of 284835840 and 285327360 bytes.

A second series used the same order and workloads. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.7650 and 1.7525 seconds
with peak resident sizes of 204062720 and 204324864 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 3.2250 and 3.2200 seconds
with peak resident sizes of 285507584 and 284868608 bytes.

User CPU changed by 6.0% and -0.7% for Substitution, and by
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

| Build | Last diagnostic or stop | Wall seconds | User seconds | Peak RSS bytes | Instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| A | 190:11 | 53.58 | 38.74 | 848,805,888 | 355,584,226,335 |
| B | stopped | 61.79 | 52.37 | 3,572,383,744 | 498,148,925,728 |

A reported step exhaustion at 190:11 (exit 3). An external observer
stopped B with SIGTERM (status 143) after sampling a resident size
above 3,100,000 KiB. This guard runs outside the checker and may
overshoot between samples. Neither run checked the root. These
different stopping conditions preclude a speed comparison.
