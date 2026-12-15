# Core terms after splitting the modules

Compare [decision 1670](../../../decisions/1670_core_term_modules.md)
with the source in `14288cd58` on an Apple M5 Pro. The OxCaml
5.4.0-ox9 harness uses `-O3 -opaque` and the native Term archive.
For each of nine pairs, alternate process order, warm each workload
once and collect the major heap before measuring. Use process CPU
milliseconds and allocated bytes per batch, including 80 bytes of
measurement overhead. The two builds produced the same checksum
for each run. Another comparison matched ten printed exception
messages and 512 checksums combining call plans, occurrence queries,
literal comparisons and state creation at different sizes.

- Compare 500,000 pairs of adjacent text literals over 128 suffixes.
- Index and consume a telescope of 128 binders 10,000 times.
- Create and fork 1,000 stores with 129 or 130 new globals and metas.
- Scan the telescope 20,000 times for a free variable.

The first split moved the binder visitor outside the recursive scan,
adding 102,400,000 bytes to the free variable batch. Moving the level
constants and explicit binders away from store creation added another
552 bytes per store. Keeping these operations together restored both
budgets. The final allocation count matched in every pair. Median CPU
time increased on both occurrence workloads.

| Workload | Bytes per batch | Before ms | After ms | Change |
| --- | ---: | ---: | ---: | ---: |
| literals | 80 | 11.532 | 11.495 | -0.32% |
| occurrence | 11120080 | 21.089 | 21.403 | 1.49% |
| store | 52848080 | 6.710 | 6.687 | -0.34% |
| free | 80 | 14.895 | 15.208 | 2.10% |

## Paired CPU samples in milliseconds, before/after

| Workload | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| literals | 11.532/10.323 | 11.521/11.553 | 11.604/11.495 | 11.569/11.679 | 11.527/11.466 | 11.558/11.547 | 11.758/11.391 | 11.484/11.300 | 11.455/11.696 |
| occurrence | 23.054/21.403 | 21.482/21.664 | 20.949/21.393 | 20.962/23.578 | 22.378/21.008 | 20.996/21.812 | 21.089/22.133 | 21.099/20.723 | 20.925/20.364 |
| store | 6.725/6.770 | 7.387/7.077 | 6.710/6.543 | 6.212/6.684 | 6.723/7.739 | 6.566/6.560 | 6.076/6.204 | 6.212/6.709 | 6.892/6.687 |
| free | 15.634/15.208 | 13.836/16.112 | 14.780/13.907 | 15.750/15.742 | 14.854/15.279 | 14.895/14.662 | 15.250/15.635 | 14.922/14.778 | 14.841/13.988 |
