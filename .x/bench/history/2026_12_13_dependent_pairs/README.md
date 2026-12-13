# Projected families and dependent pairs

The [cumulative list](checked.txt) extends the [previous 558](../2026_12_13_projected_lines/README.md)
at Cubical f92da774. Run each source separately with agx check,
one job, reference evaluation, compact diagnostics, default limits
and the checkout as include root. Eight [initial files](first.txt)
passed, including all 73 definitions of Instances.TotalCategory.Base.
Agda 2.8.0 accepted Checked402 importing them in order, SHA-256
`bb42f9887332e964e404cc6d3f9dc2d008798e859c06c11d33b0e3a075fc2dcb`.
Use the [same importer flags](../2026_12_13_reflected_set/README.md).

The same build at e39905f4 passed another 37 files under the same
limits. Agda 2.8.0 accepted both importers in list order.

| Sources | Count | Importer | SHA-256 |
| --- | ---: | --- | --- |
| [Second batch](second.txt) | 23 | Checked403 | `413ed1f3fc18e99410cb0f1a53d69cbae9d0004fa11f1433a13e017391a88ab7` |
| [Third batch](third.txt) | 14 | Checked404 | `12f9fbaea748b72b4504c0af29b55dfd37cb30fcf3bb66694a6b24776344aa61` |

With the [projection changes](../../../decisions/1075_dependent_pairs.md)
the four evaluators agree with Agda on six reduced positive cases
and five negative cases, including replacing the second component
and reconstructing a category without eta. Core, elaboration and
owned feature tests passed.

## Cost of reading back the field family

Compare the combined changes with a variant using abstract_line
in transport_second. Print the remaining budget after each check
to measure work. With a matched 220,000,000 step limit and the
same 73 definitions, ordinary readback used 218,113,641 steps.
Using quote_line took 33,235,037. Only the latter passes with
the default 100,000,000 steps. The count above uses the regular
executable without instrumentation.

With three [alternating pairs](total_category.csv) after warmup,
the median user CPU time fell 53.7% and retired instructions fell
52.4%. Repeat with one job, reference mode, a separate process per
run and /usr/bin/time -lp. Compare the file and definition count
separately from the reported remaining budget. Other corpus runs
changed the concurrent load, especially in the final pair.

| Apple Silicon macOS, medians | Wall (s) | User (s) | Peak RSS (bytes) | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| Ordinary readback | 103.38 | 72.62 | 2,297,446,400 | 590,978,240,264 |
| Bounded reuse | 35.74 | 33.65 | 2,295,873,536 | 281,475,370,202 |

## Equal-output control

Repeat the [alternating reference control](../2026_12_13_level_sums/README.md)
on HITs.FiniteMultiset.Properties and HITs.S2.Base with one job.
All [eight pairs](pairs.csv) after warmup had identical success
lines (52 and 4 definitions). Other checks ran concurrently.

| Apple Silicon macOS, medians | Wall (s) | User (s) | Peak RSS (bytes) | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| 963e8f7c | 1.245 | 1.105 | 130,998,272 | 7,611,264,152 |
| Combined changes | 1.250 | 1.110 | 130,990,080 | 7,612,174,527 |

The instruction median rose 0.01%. Timing samples overlap.
