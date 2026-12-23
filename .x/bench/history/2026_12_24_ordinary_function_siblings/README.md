# Reuse completed sibling functions on ordinary retries

Release A (b26870581) and B (the [change](../../../decisions/3822_ordinary_function_siblings.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.4350 and 1.5700 seconds
of user CPU. Maximum resident sizes were 205144064 and 205701120
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.0775
and 3.0275 seconds with peak resident sizes of 275808256 and 276430848 bytes.

A second series used the same order and workloads. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.3775 and 1.3225 seconds
with peak resident sizes of 205225984 and 205504512 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.6125 and 2.4475 seconds
with peak resident sizes of 276594688 and 277676032 bytes.

User CPU changed by 9.4% and -4.0% for Substitution, and by
-1.6% and -6.3% for Function-universe. These controls include
other activity on the host and establish no general speedup.

## Fubini proof

Run the [category command](../../../decisions/3808_categories_import_pairs.md)
on `Diagram.End.Fubini` with fresh release processes in the
order below. Column two gives the position of the resource diagnostic.

| Build | Position | Wall s | User s | System s | Peak RSS bytes | Instructions |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| A | 72:7 | 59.26 | 58.79 | 0.41 | 3150544896 | 704479049282 |
| B | 115:33 | 98.99 | 71.40 | 1.52 | 3138191360 | 688790986307 |

Both runs exhausted the unchanged budget. B advanced into the
dinaturality proof, spending 12.61 more user seconds and peaking
12,353,536 bytes lower. The runs cover different amounts of source.
