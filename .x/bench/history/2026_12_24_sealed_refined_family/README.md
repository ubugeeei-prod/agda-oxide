# Retain a refined argument of a sealed family

Release A (11b3be1dd) and B (the [change](../../../decisions/3849_sealed_refined_family.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.2100 and 1.1825 seconds
of user CPU. Maximum resident sizes were 205373440 and 205602816
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.9450
and 2.9425 seconds with peak resident sizes of 277102592 and 275955712 bytes.

A second series used the same order and workloads. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.5850 and 1.5950 seconds
with peak resident sizes of 205602816 and 205012992 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.1625 and 2.1075 seconds
with peak resident sizes of 276676608 and 277823488 bytes.

User CPU changed by -2.3% and 0.6% for Substitution, and by
-0.1% and -2.5% for Function-universe. These controls include
other activity on the host and establish no general speedup.

## Graded Type Theory

One fresh release process per input at the default work limit. The
RSS guard was 7,000,000 KiB. Use the pinned paths below for `$input`.

```sh
OCAMLRUNPARAM=b,o=12 /usr/bin/time -lp $binary check --jobs 1 --eval-mode reference --diagnostics compact --include .x/fixtures/git/graded_type_theory --include .x/fixtures/git/standard_library/src "$input"
```

- `.x/fixtures/git/graded_type_theory/Graded/Erasure/LogicalRelation/Fundamental/Nat.agda`
- `.x/fixtures/git/graded_type_theory/Graded/Erasure/LogicalRelation/Fundamental/Unit.agda`

| Input | Build | Result | Wall s | User s | System s | Peak RSS bytes | Instructions |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| Nat.agda | A | 122:12 unsolved metavariable | 134.65 | 89.87 | 0.96 | 3551920128 | 878513941428 |
| Nat.agda | B | 214:15 a named lambda binder needs a known function type | 126.69 | 89.26 | 0.94 | 3556343808 | 878672986290 |
| Unit.agda | A | 227:19 unsolved metavariable | 134.88 | 89.82 | 0.94 | 3578904576 | 878447163394 |
| Unit.agda | B | 227:19 unsolved metavariable | 126.60 | 89.34 | 0.95 | 3580755968 | 878452308297 |

Nat passes the reasoning chain at 122 and now reaches a named
lambda in a later proof. Unit still stops at the original implicit.
Neither result adds a file to the ledger.
