# Bound pruning and sparse reads of solved arguments

Release A (78fd422b9) and B (the [change](../../../decisions/3778_solved_sparse_calls.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.7700 and 1.8000 seconds
of user CPU. Maximum resident sizes were 203505664 and 203882496
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.2425
and 3.2375 seconds with peak resident sizes of 285573120 and 283197440 bytes.

A second series used the same order and workloads. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.8475 and 1.7725 seconds
with peak resident sizes of 204013568 and 203702272 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 3.1825 and 3.1700 seconds
with peak resident sizes of 284508160 and 284459008 bytes.

User CPU changed by 1.7% and -4.1% for Substitution, and by
-0.2% and -0.4% for Function-universe. These controls include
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
| A | 190:11 | 60.47 | 41.97 | 828,342,272 | 356,570,203,261 |
| B | 194:17 | 188.58 | 54.38 | 844,447,744 | 473,523,534,412 |

Both runs exited with status 3. B took more CPU time and reached a
later equation under the same checker limits. Wall time includes
concurrent work. The measurements are for different prefixes and
give no speed ratio for a successful check.
