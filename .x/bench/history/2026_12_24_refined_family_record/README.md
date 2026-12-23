# Pass the same refined record to a type family

Release A (494ec257f) and B (the [change](../../../decisions/3845_refined_family_record.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.2175 and 1.1150 seconds
of user CPU. Maximum resident sizes were 206602240 and 205029376
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.6725
and 2.7550 seconds with peak resident sizes of 277676032 and 276627456 bytes.

A second series used the same order and workloads. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.5950 and 1.5800 seconds
with peak resident sizes of 205127680 and 204849152 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.6925 and 2.6350 seconds
with peak resident sizes of 276414464 and 279035904 bytes.

User CPU changed by -8.4% and -0.9% for Substitution, and by
3.1% and -2.1% for Function-universe. These controls include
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
| Nat.agda | A | 111:9 unsolved metavariable | 117.20 | 92.86 | 1.19 | 3548954624 | 878719260227 |
| Nat.agda | B | 122:12 unsolved metavariable | 137.76 | 101.33 | 1.47 | 3553476608 | 879444100838 |
| Unit.agda | A | 227:19 unsolved metavariable | 117.62 | 93.62 | 1.18 | 3574087680 | 878917184924 |
| Unit.agda | B | 227:19 unsolved metavariable | 137.84 | 101.52 | 1.47 | 3578953728 | 879447199637 |

The first unsolved argument in Fundamental.Nat moved from the
numeral elimination to the later reasoning chain. Unit stopped at the
same argument. User CPU rose in both single runs under concurrent
builds. Neither input earns coverage credit.
