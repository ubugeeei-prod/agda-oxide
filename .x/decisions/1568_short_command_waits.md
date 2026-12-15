# Check short commands for exit before the first capture poll

An owned fixture launches three `ag2o dump` commands. Each could finish
well before the first 10 ms sleep in `Exec.run` ended. Split that sleep
into up to five 2 ms waits for commands without a progress callback.
Check the direct child and the original deadline between sleeps. After
those four extra probes, resume the 10 ms interval. This bounds the extra
work independently of command duration.

Keep the initial capture check, the ordinary capture interval and the
final check of each file before reading it. Streaming commands still
drain and check both files before every exit check. The existing cleanup
continues to stop and reap the child on failure. The exit check still
precedes the timeout check. Scheduling can change which check first
observes a command that finishes near the deadline.

## Measurements

Compare `19926b81b` and the revised `lib/exec` in one native process
on Apple M5 Pro, macOS arm64, pinned OxCaml 5.4.0-ox9 with `-g -O3`.
Alternate the first version by command and round. Time the complete
`Exec.run` call, including process creation, file capture and cleanup.
Use `Unix.gettimeofday`, `Unix.times` and `Gc.allocated_bytes`. Compare
exit status and both captured byte strings after each pair.

Use the same Dune development build of `ag2o` for both. In filename order
run `dump lossless`, `dump hir` and `dump clif` on each of the 24
`ch02_core_language` fixtures, with compact diagnostics, color disabled,
the owned features include directory, 60 s timeout and 1 MiB per stream.
Four rounds give 288 pairs per run. All results agreed.

| Mean per command | Before | After | Repeat before | Repeat after |
| --- | ---: | ---: | ---: | ---: |
| Elapsed ms | 13.246 | 8.367 | 13.843 | 10.020 |
| Parent CPU ms | 1.031 | 1.028 | 1.411 | 1.404 |
| Child CPU ms | 5.288 | 5.327 | 6.645 | 6.587 |
| Parent bytes | 12,833 | 12,475 | 12,843 | 12,540 |

Run the same three modes on `ch02_core_language/ex02_modules_and_postulates`
and `ch33_safe_agda/ex02_axioms` for 30 rounds after two warm-ups.
Checking file sizes on every early wake increased parent CPU by 4.64%
and allocation by 7.37% with 2, 4 and 4 ms waits. Skipping the extra
file checks with those waits saved 5.62% elapsed. The five shorter
waits also catch commands finishing between 6 and 10 ms.

On the shared host, three 180-pair runs of the final version reduced
mean elapsed time by 6.75%, 6.09% and 35.79%. Parent CPU changed by
+2.25%, +1.11% and −1.01%. The first two runs had slower `clif` means
(+3.09% and +0.34%). All 540 pairs returned identical results.

Each run also compared ten children that wrote to both streams, slept
350 ms and exited 17, and ten with a 40 ms timeout. Status and output
agreed. Mean elapsed changes for the long commands ranged from −0.55%
to +0.25%. In the last run, mean parent CPU increased from 2.19 to
2.30 ms for long commands and 1.19 to 1.31 ms for timeouts.

Native tests cover exact and exceeded capture limits, live streaming,
timeouts and reaping after a callback exception. The Agda lifecycle
model counts polls. Actual scheduling and full `x test` elapsed time
remain outside this comparison.
