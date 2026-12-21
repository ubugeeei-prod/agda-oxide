# Resolve overloaded record patterns in typed let bindings

The reference release at `cd703c7d2` plus this change checks
3,650 definitions of Graded Type Theory's Quotient introduction in
123.15 s user and 2,870,362,112 bytes peak RSS. Previously the
constructor name in a local definition at 1691:17 was ambiguous.

[Four-mode checks](probes.tsv) match Agda 2.8.0 with double checking
on 12 accepted and 19 rejected examples. The diagnostic for a data
domain with a mixed constructor name is incomplete coverage here
and ShouldBeRecordPattern in Agda. Lint and 1,279 named tests passed.

[ABBA controls](controls.tsv) compare 512 typed lets on the pinned
release before and after the change. Both check 1,025 definitions
and reject the bad result at 3080:23. User times were 0.02 s.
Maximum RSS for the positive case fell from 28,983,296 to 28,721,152
bytes and retired instructions fell from about 323 to 310 million.
