# Prefer pair fields and rigid applications during bounded inspections

Release A (8548c762b) and B (the [change](../../../decisions/3840_bounded_pair_images.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.4350 and 1.5625 seconds
of user CPU. Maximum resident sizes were 205029376 and 205324288
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.0825
and 3.0900 seconds with peak resident sizes of 276267008 and 276512768 bytes.

A second series used the same order and workloads. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.6300 and 1.6150 seconds
with peak resident sizes of 205307904 and 205537280 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 3.1275 and 3.1100 seconds
with peak resident sizes of 276692992 and 276578304 bytes.

User CPU changed by 8.9% and -0.9% for Substitution, and by
0.2% and -0.6% for Function-universe. These controls include
other activity on the host and establish no general speedup.

## Fubini proof

Run the [category command](../../../decisions/3808_categories_import_pairs.md)
on `Diagram.End.Fubini` with fresh release processes in the
order below. Column two gives the position of the resource diagnostic.

| Build | Position | Wall s | User s | System s | Peak RSS bytes | Instructions |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| A | 105:79 | 111.88 | 73.40 | 1.03 | 3182247936 | 700094714486 |
| B | 105:36 | 138.20 | 81.46 | 1.75 | 3162144768 | 700709620277 |

Both processes ran to a resource diagnostic in the same proof. The new
run spent more user time while reaching the enclosing application.
Neither run counts towards coverage.
