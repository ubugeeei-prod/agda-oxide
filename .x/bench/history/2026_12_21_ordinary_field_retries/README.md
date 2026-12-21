# Reuse a completed function field on an ordinary retry

The [ABBA controls](controls.tsv) compare release builds at
`e2234ba80` before and after this change. The baseline executable
`gg301n` comes from `843078bae` with the same processor sources.
Both builds use one job, reference evaluation, default limits,
compact diagnostics and `OCAMLRUNPARAM=o=35`.

Both check the dependent pair and reject its invalid equality and
open argument at the same locations. Agda 2.8.0 with double checking
also accepts only the first case. Maximum RSS rose by up to 65,536
bytes for these controls. The 399 definitions of TypeTopology's
PerfectMaps took 1.045 and 1.035 s mean user time. The largest peak
RSS rose from 126,894,080 to 128,172,032 bytes.

## Groups.Free

With `OCAMLRUNPARAM=o=25` and otherwise the same settings the
baseline exhausted the default checking budget after 23.56 s user
time at 456,474,624 bytes peak RSS. The candidate checked all 1,796
definitions in 21.33 s user time at 435,077,120 bytes peak RSS.
The results differ, so these times do not measure an equal-output
speedup. Cached, native and projection evaluation also finished
with 1,796 definitions.

The new regression reproduced the duplicate comparison on the
previous checking path. Release lint, 2,498 named cases across 26
suites and 30 module system HIR comparisons passed.

## Integration with deferred proof calls

The [combined controls](combined.tsv) repeat the comparison on
`56f49c435`, which defers some calls in the second field of a pair.
The unmodified build (`tt313o`) still exhausted the checking budget on
Groups.Free in 27.62 s user time at 449,019,904 bytes peak RSS. With the
change (`tt313n`), reference evaluation completed in 25.95 s user time
at 442,695,680 bytes peak RSS. All four evaluators agreed again.

PerfectMaps rose from 1.425 to 1.440 s mean user time and from
126,156,800 to 126,648,320 bytes maximum RSS. Retired instructions
fell by 0.21%. The pair controls kept their results with maximum RSS
down by 32,768 bytes each. The invalid equality cost 0.15% more
instructions. The combined build passed lint, 2,499 named cases and
the same 30 HIR comparisons.
