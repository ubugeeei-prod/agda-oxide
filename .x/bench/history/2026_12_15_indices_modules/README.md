# Separate index fields, equations and unification

Compare the split with `64efd7b27` on OxCaml 5.4.0-ox9. Build both native
executables with Dune using `-O3 -zero-alloc-check all` on the library.
Use the same original 75 cases through the source checker, keeping
their assertions. Warm each suite once, measure every case once, then
collect the major heap and measure four passes with `Sys.time` and
`Gc.allocated_bytes`. Measure process instructions and peak memory
footprint with macOS `/usr/bin/time -l`. Alternate the run order, starting
with the original. The table gives the median paired change and the raw
original/split values.

Keeping constructor opening separate from case enumeration raised four-pass
allocation from 970,696,368 to 971,234,800 bytes. Colocating them reduced it
to 970,969,072 bytes. Bypassing the empty equation telescope saved another
5,897,600 bytes. Preparing the eta helpers only for lambdas reduced the final
count to 964,876,368 bytes. The counts were stable over all four pairs.
Every case allocated less, including the local application case that still
allocated 224 extra bytes after the empty-list change. Timing was mixed.

| Measure | Change | 1 | 2 | 3 | 4 |
| --- | ---: | ---: | ---: | ---: | ---: |
| CPU seconds | -0.04% | 0.553819/0.561160 | 0.568462/0.577442 | 0.568706/0.560753 | 0.601297/0.526196 |
| Retired instructions | -0.15% | 6626166137/6599304870 | 6604375161/6595755826 | 6599153230/6601422863 | 6606933662/6595529135 |
| Peak bytes | -0.16% | 15188376/15188376 | 15221144/15155584 | 15204760/15155584 | 15188376/15188376 |
