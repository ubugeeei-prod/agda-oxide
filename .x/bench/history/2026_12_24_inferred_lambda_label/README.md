# Keep the public label of an inferred lambda argument

Release A (b8b5d82de) and B (the [change](../../../decisions/3850_inferred_lambda_label.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.9575 and 0.9625 seconds
of user CPU. Maximum resident sizes were 204668928 and 204636160
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.8650
and 1.8825 seconds with peak resident sizes of 274874368 and 275054592 bytes.

A second series used the same order and workloads. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 0.9900 and 0.9900 seconds
with peak resident sizes of 204832768 and 204832768 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.6700 and 2.6775 seconds
with peak resident sizes of 276676608 and 276676608 bytes.

User CPU changed by 0.5% and 0.0% for Substitution, and by
0.9% and 0.3% for Function-universe. These controls include
other activity on the host and establish no general speedup.

## Graded Type Theory

One fresh release process per input at the default work limit. The
RSS guard was 7,000,000 KiB. Use the pinned paths below for `$input`.

```sh
OCAMLRUNPARAM=b,o=12 /usr/bin/time -lp $binary check --jobs 1 --eval-mode reference --diagnostics compact --include .x/fixtures/git/graded_type_theory --include .x/fixtures/git/standard_library/src "$input"
```

- `.x/fixtures/git/graded_type_theory/Graded/Erasure/LogicalRelation/Fundamental/Nat.agda`

| Input | Build | Result | Wall s | User s | System s | Peak RSS bytes | Instructions |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| Nat.agda | A | 214:15 a named lambda binder needs a known function type | 126.69 | 89.26 | 0.94 | 3556343808 | 878672986290 |
| Nat.agda | B | pass | 109.27 | 86.42 | 0.81 | 3566649344 | 878784568313 |

The new build checks all 1,851 definitions after reaching the
previously rejected binder. Its run includes the rest of the file.
Only the reference mode is measured here.
