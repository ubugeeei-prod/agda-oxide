# Retain deferred calls and projections under identity

Release A (17cefacfb) and B (the [change](../../../decisions/3793_identity_projected_calls.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
B used `494009c67` with this change before the code for inverse
positions moved from `rename_inverse.ml` to `rename_positions.ml`.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5850 and 1.6225 seconds
of user CPU. Maximum resident sizes were 207962112 and 207503360
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.0575
and 3.0425 seconds with peak resident sizes of 280477696 and 281214976 bytes.

A second series used the same order and workloads. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.7425 and 1.7075 seconds
with peak resident sizes of 207634432 and 207372288 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 3.2400 and 3.2275 seconds
with peak resident sizes of 281001984 and 281329664 bytes.

User CPU changed by 2.4% and -2.0% for Substitution, and by
-0.5% and -0.4% for Function-universe. These controls include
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
| B | 231:34 | 146.50 | 73.42 | 885,719,040 | 660,302,209,812 |

B reaches 231:34 after A stops at 210:5. Both exited 3 and neither
counts towards coverage. B spent more user CPU and memory on the
longer prefix. These runs do not establish a speedup.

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
