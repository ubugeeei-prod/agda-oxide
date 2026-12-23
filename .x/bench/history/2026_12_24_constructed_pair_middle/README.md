# Keep the free suffix after a constructed middle field

Release A (88202aa3e) and B (the [change](../../../decisions/3847_constructed_pair_middle.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.9875 and 1.0200 seconds
of user CPU. Maximum resident sizes were 204652544 and 204767232
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.8900
and 1.9225 seconds with peak resident sizes of 275038208 and 275218432 bytes.

A second series used the same order and workloads. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.2150 and 1.1350 seconds
with peak resident sizes of 205127680 and 205275136 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.7475 and 2.8900 seconds
with peak resident sizes of 276430848 and 276676608 bytes.

User CPU changed by 3.3% and -6.6% for Substitution, and by
1.7% and 5.2% for Function-universe. These controls include
other activity on the host and establish no general speedup.

## Graded Type Theory

One fresh release process per input at the default work limit. The
RSS guard was 7,000,000 KiB. Use the pinned paths below for `$input`.

```sh
OCAMLRUNPARAM=b,o=12 /usr/bin/time -lp $binary check --jobs 1 --eval-mode reference --diagnostics compact --include .x/fixtures/git/graded_type_theory --include .x/fixtures/git/standard_library/src "$input"
```

- `.x/fixtures/git/graded_type_theory/Graded/Heap/Typed/Reduction.agda`

| Input | Build | Result | Wall s | User s | System s | Peak RSS bytes | Instructions |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| Reduction.agda | A | 236:49 unsolved metavariable | 226.77 | 178.99 | 2.50 | 3921297408 | 1605521789352 |
| Reduction.agda | B | 413:23 ambiguous constructor | 217.57 | 179.51 | 1.70 | 4396679168 | 1606479459576 |

The checker now passes the conversion at line 236 and stops at a
later overloaded constructor. The runs cover different amounts of
the proof and include concurrent host activity. Peak memory rose
while processing the additional clauses. There is no coverage credit.
