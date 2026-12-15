# Share host links across scalar witness cases

The Boolean and natural lowering suites built and linked a separate
executable for each ordinary witness. Their test-only runner now lowers
the entries in each witness list into one object. The driver's comparisons
check the returned I64 words in order and report the first mismatching
name. The dedicated ABI checks link individual objects. The arity and
visit controls exercise the public lowering functions.

Each Boolean or natural witness is still executed as linked code. The
Boolean suite compares false with 0 and true with 1. The total host links
decrease from 22 to 9 in the Boolean suite and from 20 to 8 in the
natural suite. They pass 11 Boolean and 14 natural named cases.

Dune 3.22.2 on Apple M5 Pro recorded the two scalar test actions at two
jobs on each build. Both traces use the process runner from
`fabdf2cfa` with the short-command waits. Concurrent machine load varied,
so the elapsed measurements describe these runs.

| Suite | Host links before → after | Elapsed seconds before → after | Process CPU seconds before → after |
| --- | ---: | ---: | ---: |
| Boolean | 22 → 9 | 29.356 → 3.074 | 3.029 → 1.119 |
| Natural | 20 → 8 | 28.663 → 2.644 | 2.756 → 0.977 |
