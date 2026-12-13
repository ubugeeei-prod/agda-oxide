# Category indices and primitive sources

At [f61b41cb](https://github.com/ubugeeei-prod/agda-oxide/commit/f61b41cbc857b56f2bf6957144cad8c3777ff2f7)
repeat the [previous run](../2026_12_13_category_and_primitive_checks/README.md)
on Darwin arm64 with a fresh dev process per file, a 30-second deadline
and a 65,536-byte cap per stream. Other builds ran concurrently.

```sh
./x corpus --fixture agda_categories --fixture agda --jobs 8 --output .tools/more
```

The [report](results.json) has 52 incomplete checks. The
[primitive comparison](compare_agda.json) retained 10 successes and
26 rejections. The [category comparison](compare_agda_categories.json)
records 442 of 502 accepted, eight rejected, 17 resource limits and
35 timeouts. Five previous rejections now pass, including Monad.Graded
and both Setoids examples. Six timeouts passed and five successes
timed out. See [inherited index order](../../../decisions/1008_inherited_index_order.md).

## Deadline retries

Select previously successful files that missed this deadline, including
the earlier [longer retries](../2026_12_13_category_and_primitive_checks/README.md#deadline-retries).
Run each separately with the same arguments and a 90-second deadline,
one at a time. A local build of the same checker sources had SHA-256
`be84d5e4cfdecd247b6e24fda25192960de5d0a49d9c4addf9af51a2e5798ee6`.
Its binary differs from the one in the report. All [11 retries](retries.tsv)
passed in 33.85 to 89.21 seconds. The union contains 453 distinct files.
The timed count stays 442. Agda 2.8.0
[checked all 502 sources](../2026_12_13_category_and_primitive_checks/README.md#upstream-source-check)
on these fixture revisions.
