# Separate dependency discovery from generalization

Compare the split with `3c7b9b049` on OxCaml 5.4.0-ox9. Build both native
executables with Dune using `-O3 -zero-alloc-check all` on the library.
Use the same original 39 cases through the source checker, keeping
their assertions. Warm each suite once, measure every case once, then
collect the major heap and measure four passes with `Sys.time` and
`Gc.allocated_bytes`. Measure process instructions and peak memory
footprint with macOS `/usr/bin/time -l`. Alternate the run order, starting
with the original. The table gives the median paired change and the raw
original/split values.

The initial split raised four-pass allocation from 503,834,224 to
504,106,576 bytes for the 38 cases, and from 7,277,930,256 to 7,281,437,648
for the differential test of 1,500 declarations. Avoiding unnecessary
partitions, appends and empty variable walks brought those totals to
502,831,344 and 7,260,424,304 respectively. Skipping the empty instance list
reduced them to 502,502,384 and 7,254,917,744. All 39 cases allocated less,
with identical byte counts across pairs. CPU results were mixed, including
a 2.45% rise in the median paired time on the smaller suite.

| Measure | Change | 1 | 2 | 3 | 4 |
| --- | ---: | ---: | ---: | ---: | ---: |
| CPU seconds | +2.45% | 0.336892/0.324100 | 0.345085/0.353356 | 0.300827/0.313671 | 0.266538/0.273196 |
| Differential CPU seconds | -0.23% | 4.726544/4.581161 | 4.389063/4.503773 | 4.370111/3.969630 | 3.319902/3.753600 |
| Retired instructions | -0.06% | 54693464172/54574418631 | 54565767575/54575631278 | 54531898910/54502831341 | 54525423472/54486143600 |
| Peak bytes | -0.46% | 16056752/16073136 | 16007552/15843736 | 16269744/16023984 | 15991168/16236952 |
