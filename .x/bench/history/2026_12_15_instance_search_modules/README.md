# Instance candidate and trial modules

Compare the pinned Darwin arm64 OxCaml build of `4cfd3a262` with
the same source plus the module split. PS-Lenses at `c528a6b8`
uses standard library `2a5a0dec`. Replay all 23 PS-Lenses modules
independently with default limits in reference, cached, projection,
and native mode. All 92 checked outputs match the
[previous PS-Lenses results](../2026_12_15_delayed_postfix_projections/README.md)
byte-for-byte.

For the cost comparison, warm each build once and run
`/usr/bin/time -lp` in before, after, after, before order. Set
`L` to PS-Lenses or to agda-categories `02be9337`'s `src`,
`S` to the standard library's `src`, and `FILE` to the named
module under `L`.

```sh
ag2o check --jobs 1 --diagnostics compact --eval-mode reference \
  --include "$L" --include "$S" "$FILE"
```

The outputs match before and after for 457 definitions in
`FilterExample.agda` and 1,128 definitions in
`Categories/Category/Construction/Grothendieck.agda`.

| Workload | Build | Elapsed s | User s | Maximum RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| FilterExample | Before | 1.83 | 1.55 | 207585280 | 10793179140 |
| FilterExample | After | 1.77 | 1.56 | 207044608 | 10773859513 |
| FilterExample | After | 1.72 | 1.51 | 207044608 | 10781596460 |
| FilterExample | Before | 2.02 | 1.55 | 207798272 | 10787711884 |
| Grothendieck | Before | 8.25 | 7.26 | 856031232 | 62156100278 |
| Grothendieck | After | 7.61 | 7.09 | 856473600 | 62101903680 |
| Grothendieck | After | 8.27 | 7.14 | 855883776 | 62095981776 |
| Grothendieck | Before | 7.34 | 6.87 | 856129536 | 62026641617 |

Mean retired instructions decreased 0.12% for FilterExample and
increased 0.01% for Grothendieck. Mean peak memory changed by less
than 0.4% for each workload. Elapsed samples include concurrent
project verification.
