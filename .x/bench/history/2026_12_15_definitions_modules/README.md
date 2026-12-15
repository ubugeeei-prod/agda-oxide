# Separate clause compilation and definition checking

Compare the split with `385790ab0` on OxCaml 5.4.0-ox9. Build both native
executables with Dune using `-O3 -zero-alloc-check all` on the library.
Use the same original 40 cases through the source checker, keeping
their assertions. Warm each suite once, measure every case once, then
collect the major heap and measure four passes with `Sys.time` and
`Gc.allocated_bytes`. Measure process instructions and peak memory
footprint with macOS `/usr/bin/time -l`. Alternate the run order, starting
with the original. The table gives the median paired change and the raw
original/split values.

The initial split raised four-pass allocation from 729,899,216 to
730,243,152 bytes. Checking for a later clause before preparing helpers
lowered it to 730,130,256. Avoiding empty range and row work and walking
catch-all annotations directly brought it to 730,072,464. Keeping sealed
body checks with their callers reduced it to 730,024,496. Reusing the
first root brought the final count to 729,656,752. Allocation fell in
every case and stayed stable across pairs. Peak memory rose slightly.

| Measure | Change | 1 | 2 | 3 | 4 |
| --- | ---: | ---: | ---: | ---: | ---: |
| CPU seconds | -5.17% | 0.493808/0.485649 | 0.498774/0.452121 | 0.498369/0.455052 | 0.431977/0.443253 |
| Retired instructions | -0.21% | 5118785457/5089465273 | 5092014320/5083457468 | 5096378083/5083700014 | 5080122472/5077772520 |
| Peak bytes | +0.27% | 15237504/15335880 | 15286704/15303064 | 15286704/15286680 | 15253912/15319472 |
