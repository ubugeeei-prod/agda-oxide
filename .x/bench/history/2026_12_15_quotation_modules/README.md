# Reflected syntax modules

[Decision 1632](../../../decisions/1632_quotation_modules.md)

Compare `cd826c3c8` with the quotation module split using pinned OxCaml
5.4.0-ox9, Dune 3.22.2, the release profile and one build job on a
shared Apple M5 Pro running macOS 26.4.1. Build the original
`quotation_test.ml` entry as a callable function in both binaries.
This keeps the driver and all assertions fixed, including negative
diagnostics, checked reflection and let expansion exhaustion.

Run serially in fresh processes. Discard one warmup pair and alternate
the first build. In each process execute the whole suite once, collect
a full major cycle and measure one more pass using `Sys.time` and
`Gc.allocated_bytes`. Compare the complete suite output. The separately
registered tests also passed in their original order and retained all
104 test strings and 70 implementation strings.

Across [12 pairs](quotation.csv) median CPU time was 241.714 ms before
and 241.210 ms after. The median change within pairs was +1.68%, with
seven slower pairs. Allocation fell from 321,065,352 to 321,065,296
bytes in every pair. These results cover end-to-end checker cases and
do not establish a timing improvement.
