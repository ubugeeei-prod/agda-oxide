# Measure the cost of retaining wide calls under identity

Release A (17cefacfb) and B (the [trial](../../../decisions/3792_identity_call_trial.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
B used the same base with the experimental identity rule. The trial
was discarded. All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.7400 and 1.7625 seconds
of user CPU. Maximum resident sizes were 207814656 and 209666048
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.2600
and 3.4800 seconds with peak resident sizes of 280100864 and 292372480 bytes.

A second series used the same order and workloads. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.8400 and 1.8425 seconds
with peak resident sizes of 207699968 and 209223680 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 3.2675 and 3.5075 seconds
with peak resident sizes of 281083904 and 293601280 bytes.

User CPU changed by 1.3% and 0.1% for Substitution, and by
6.7% and 7.3% for Function-universe. These controls include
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
| A | 210:5 | 145.29 | 68.92 | 837,402,624 | 599,887,065,770 |
| B | 231:34 | 228.28 | 77.73 | 974,536,704 | 669,206,677,532 |

Both runs exited 3. B got farther and spent more user time and
memory before stopping. These are different prefixes of the file.

## Solution set condition

Use the pinned agda-categories and standard library trees.

```sh
dir=.x/fixtures/git
rtk proxy env OCAMLRUNPARAM=b,o=25 /usr/bin/time -lp ag2o check \
  --jobs 1 --eval-mode "$mode" --diagnostics compact \
  --include "$dir/agda_categories/src" --include "$dir/standard_library/src" \
  "$dir/agda_categories/src/Categories/Category/Complete/Properties/SolutionSet.agda"
```

In reference mode A exhausted the budget at 96:66 after 58.03 seconds
(29.60 user, 1,971,322,880 bytes peak RSS). B checked 335 definitions in
[all four modes](solution_set.tsv). This root already belongs to the
cumulative inventory. Its importers require independent checks.
