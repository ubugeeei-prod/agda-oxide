# Reuse repeated rigid arguments after a local solve

Release A (2e935ee22) and B (the [change](../../../decisions/3810_rigid_argument_trees.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.9825 and 2.0975 seconds
of user CPU. Maximum resident sizes were 205258752 and 205012992
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.2800
and 3.2825 seconds with peak resident sizes of 278265856 and 276955136 bytes.

A second series used the same order and workloads. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.7450 and 1.7575 seconds
with peak resident sizes of 205586432 and 205291520 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 3.1475 and 3.1600 seconds
with peak resident sizes of 277643264 and 278331392 bytes.

User CPU changed by 5.8% and 0.7% for Substitution, and by
0.1% and 0.4% for Function-universe. These controls include
other activity on the host and establish no general speedup.

Retired instructions changed by less than 0.1% in either direction
on both controls in each series. The largest observed increase in
peak RSS among the four comparisons was 688,128 bytes in the second
Function-universe series.

## Repeated rigid arguments

Count checker steps in a development build with the change.
Use a fresh reference state per cell with 10,000,000 steps and
unique inference. Call `Eval.with_record_lines` and solve one fresh
meta with the zero universe as in the [regression](../../../../agda-oxide/semantics/core/unify/unify_rigid_support_test.ml).
Run `Unify.unify st Unify.Solve 2 (rigid_tree n) (rigid_tree n)` on two
independent copies of the [test tree](../../../../agda-oxide/semantics/core/unify/unify_fixture_test.ml).
Only the run with the table wraps the solution and the
comparison in `Unify.Transport.with_call_checks`. Each comparison
succeeds at zero depth with no pending equations. The difference
in fuel includes setting the solution.

| Depth | Without table | With table |
| ---: | ---: | ---: |
| 6 | 63 | 63 |
| 10 | 1,023 | 1,023 |
| 12 | 4,095 | 4,095 |
| 14 | 16,383 | 4,099 |
| 15 | 32,767 | 4,101 |
| 16 | 65,535 | 4,103 |
| 18 | 262,143 | 4,107 |
| 20 | 1,048,575 | 4,111 |

These are step counts for a shared argument tree in one equation.
The next subtree comparison can hit both original graphs by
identity. Independently rebuilt children need a structural probe.

## End proof

Run the [category command](../../../decisions/3808_categories_import_pairs.md)
on `Diagram.End.Parameterized` in ABBA order. The builds have the same
release settings. B includes the production change in `unify_transport.ml`.
All four fresh processes exited 3 with the same resource diagnostic
at 213:47. Keep the file outside the checked set.

| Build | Wall s | User s | System s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: | ---: |
| A | 116.24 | 80.97 | 1.86 | 2787803136 | 763877187535 |
| B | 262.42 | 88.57 | 2.11 | 2809757696 | 758903942512 |
| B | 119.96 | 84.82 | 1.78 | 2826518528 | 758177145888 |
| A | 131.02 | 91.71 | 3.34 | 2617999360 | 766154156691 |

Mean user CPU changed by 0.41% and mean retired instructions by
-0.85%. Peak RSS varied between runs. This comparison covers work
up to exhaustion of the checking budget. It gives no time to
successful completion.
