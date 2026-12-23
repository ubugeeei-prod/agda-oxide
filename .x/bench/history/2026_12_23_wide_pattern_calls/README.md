# Keep wide calls through variable patterns

Release A (06d9737ad) and B (the [change](../../../decisions/3783_wide_pattern_calls.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
Build B used `40f290f6a` and the core implementation changes in this
commit, before the subsequent lexer and declaration refactors.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.7575 and 1.7450 seconds
of user CPU. Maximum resident sizes were 204079104 and 204931072
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.1650
and 3.0975 seconds with peak resident sizes of 284196864 and 281247744 bytes.

A second series used the same order and workloads. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.7050 and 1.7475 seconds
with peak resident sizes of 204242944 and 205406208 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.5025 and 2.8225 seconds
with peak resident sizes of 284524544 and 282279936 bytes.

User CPU changed by -0.7% and 2.5% for Substitution, and by
-2.1% and 12.8% for Function-universe. These controls include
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
| A | 194:17 | 144.89 | 52.50 | 845,463,552 | 473,062,612,080 |
| B | 210:5 | 82.84 | 67.38 | 842,842,112 | 599,475,922,227 |

B reaches 210:5 after A stops at 194:17. Both processes exited 3
after exhausting the checking budget. B uses more user CPU and
slightly less peak memory on this longer prefix. The runs do
different work and give no speedup estimate. Neither counts toward
coverage.
