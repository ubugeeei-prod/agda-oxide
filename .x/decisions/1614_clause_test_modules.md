# 1614. Colocate clause test groups by the judgment they check

Keep the pattern, clause, and copattern test executables and their
suite names. Separate generated differential cases from the named
judgments. Group clause cases by constructor refinement, empty
domains, reachable rows, and proof elimination. Group copattern
cases by dependent fields, mixed heads, paths, field arguments,
and guarded fields. The field tests share their existing pair
source.

All test files in these three targets fit within 613 lines.
The native executables produce byte-for-byte identical progress
logs before and after the split. These include 149 named judgment
cases and the three differential cases against the frozen Agda
2.8.0 verdicts for 9,000 generated inputs. The pinned build,
`@fmt`, and `@lint` pass.
