# Separate record field declarations and eta tests

Compare the native source checker with the original at `b596a1d7b`.
Build on OxCaml 5.4.0-ox9 with Dune and library flags
`-O3 -zero-alloc-check all`. Use the same 37 record tests and the
eta differential test with seed 2, 3,000 generated cases and its pinned
Agda verdicts. Keep all assertions, warm each suite once and measure
allocation for each case once. Collect the major heap, then measure four
passes of the suite with `Sys.time` and `Gc.allocated_bytes`.

Moving only the prefix check raised four-pass allocation from 501,425,712
to 501,430,352 bytes on the ordinary suite and from 13,133,385,808 to
13,133,481,808 bytes on the generator. The tail scan reduced those totals
to 501,400,976 and 13,132,825,744 bytes. All pairs agreed. Of the 38
individual cases, 37 allocated less and one matched.

Median paired CPU changes were +0.14% for ordinary cases and +3.81% for
the generator. Retired instructions changed by +0.08% and peak memory
footprint by +0.25%. The first six pairs showed CPU increases of 5.49%
and 10.01% respectively. We repeated four pairs at lower host load.
The variation in involuntary context switches makes timing differences
hard to attribute to the scan.

Each cell shows original / split. Run the original first in odd pairs and
the split first in even pairs. Instructions, peak bytes and involuntary
context switches cover the whole process via macOS `/usr/bin/time -l`.

| Pair | Ordinary CPU seconds | Generator CPU seconds | Instructions | Peak bytes | Involuntary switches |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 0.211986 / 0.206093 | 5.548122 / 5.987726 | 96756333475 / 96831172003 | 16253312 / 16236928 | 7368 / 12065 |
| 2 | 0.246982 / 0.277621 | 6.400581 / 7.896882 | 96720691582 / 96936152660 | 16351664 / 17285528 | 5793 / 22403 |
| 3 | 0.207817 / 0.204873 | 5.358460 / 5.413914 | 96705549207 / 96707781331 | 16761216 / 16236952 | 4979 / 2930 |
| 4 | 0.216505 / 0.203053 | 5.495030 / 5.433027 | 96747978694 / 96724486783 | 16236928 / 16269720 | 8827 / 4564 |
| 5 | 0.199313 / 0.226689 | 5.500264 / 6.793209 | 96712277484 / 96861629033 | 16220544 / 16744832 | 5449 / 17458 |
| 6 | 0.218301 / 0.246907 | 6.242777 / 6.997379 | 96740466952 / 96830441702 | 16236928 / 16810416 | 7628 / 14493 |
| 7 | 0.203240 / 0.206684 | 5.320447 / 5.389686 | 96687587386 / 96726439400 | 16253312 / 16236928 | 3130 / 4978 |
| 8 | 0.206301 / 0.202979 | 5.247521 / 5.335280 | 96674093060 / 96701800706 | 16236928 / 16286104 | 2094 / 2968 |
| 9 | 0.196690 / 0.211178 | 5.323707 / 5.572682 | 96671636876 / 96746543218 | 16236928 / 16744832 | 2349 / 7187 |
| 10 | 0.220461 / 0.208729 | 5.360165 / 5.517603 | 96697753478 / 96768895681 | 16253336 / 16220520 | 4067 / 8498 |
