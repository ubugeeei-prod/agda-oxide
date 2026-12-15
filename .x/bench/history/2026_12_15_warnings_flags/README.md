# Warning lookup and Boolean flags

Compare the pinned native build of `085af0fe2` with the split in
[decision 1687](../../../decisions/1687_warnings_and_flags.md). Each
process measures both workloads after 50 warm-up iterations and a full
major collection per workload. Alternate process order across seven
pairs. Time each loop with `Sys.time` and read `Gc.allocated_bytes`
across the same loop.

- Fold over all 157 warning names 1,000 times. Require exact reverse
  lookup and sum the spelling lengths and default enablement bits.
  Both checksums were 3,484,000.
- Apply `--safe --without-K --no-eta-equality --exact-split --no-exact-split`
  to `Options.default` 10,000 times. Reuse the words, then sum the
  resulting safe, without-K, postfix projection, qualified instance and
  import sort bits. Both checksums were 50,000.

| Workload | Build | Allocated bytes | CPU ms |
| --- | --- | ---: | --- |
| Warnings | Before | 2,512,080 | 43.810, 42.942, 42.504, 43.004, 42.495, 45.262, 44.169 |
| Warnings | After | 2,512,080 | 41.721, 42.668, 43.296, 43.072, 43.369, 45.892, 42.629 |
| Options | Before | 19,360,080 | 8.802, 9.457, 9.851, 8.903, 8.763, 8.929, 9.489 |
| Options | After | 19,360,080 | 8.793, 9.133, 9.469, 9.436, 9.022, 9.487, 8.723 |

Median CPU rose 0.16% and 2.28% respectively. For the whole process
`/usr/bin/time -lp` reported median retired instructions of 697,339,268
and 701,707,155 (+0.63%). Median peak footprint was 10,387,816 bytes
for both builds. Allocation was unchanged.
