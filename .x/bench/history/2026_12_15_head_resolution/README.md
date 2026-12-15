# Name resolution and application planning

Compare the Heads split with `cbbbde945` using the same OxCaml 5.4.0-ox9
Dune build, with `-O3 -zero-alloc-check all` on Heads. Run the original
80 source cases and the two differential cases through their ordinary
checking entry points. Require all assertions and compare progress traces.
For each suite, warm once, measure each case once with
`Gc.allocated_bytes`, collect the major heap, then measure four passes with
`Sys.time` and allocation counters. Each process runs all three suites.
Alternate the two executables over six pairs, starting with the split.

All 82 individual cases allocated less. The four-pass byte counts matched
in all six pairs for each executable. CPU measurements on this shared host
vary considerably. The median paired changes and the changes between
medians disagree on two suites, so no timing gain is claimed.

| Suite | Original bytes | Split bytes | Change | CPU change between medians | Median paired CPU change |
| --- | ---: | ---: | ---: | ---: | ---: |
| Heads | 1,965,055,568 | 1,874,982,736 | -4.58% | -1.42% | +1.23% |
| Erasure differential | 15,005,365,456 | 14,419,929,808 | -3.90% | +0.63% | +3.25% |
| Irrelevance differential | 14,862,461,360 | 14,302,842,096 | -3.77% | -8.92% | +7.00% |

CPU seconds for the four passes, original/split in each column.

| Suite | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Heads | 1.154527/1.363392 | 1.267678/1.017023 | 1.150975/1.208096 | 1.281323/1.284865 | 0.881049/0.866596 | 1.041932/1.064618 |
| Erasure differential | 8.706583/9.111662 | 8.036364/8.542675 | 8.896635/7.163035 | 7.634355/7.933186 | 6.592910/6.472047 | 7.917299/8.121352 |
| Irrelevance differential | 8.510733/8.012647 | 8.287906/8.922211 | 7.861688/8.405238 | 8.358484/6.696270 | 5.587092/6.691445 | 6.058747/6.488229 |

Two additional pairs with macOS `/usr/bin/time -l` include process startup,
warm-up and all measured cases. Instructions fell by 0.50% and 0.41%.
Peak memory footprint rose by 966,656 and 442,344 bytes.

| Order | Original instructions | Split instructions | Original peak bytes | Split peak bytes |
| --- | ---: | ---: | ---: | ---: |
| Original first | 211,805,793,770 | 210,748,951,302 | 20,627,864 | 21,594,520 |
| Split first | 211,721,349,960 | 210,843,313,112 | 21,463,472 | 21,905,816 |
