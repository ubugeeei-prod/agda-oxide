# Schedule independent CLI test sections in Dune

The single CLI test process runs every case in sequence. Profiling on an
Apple M5 Pro showed the longest waits in tests that build and launch native
executables and independently link C callers against emitted objects. Some
cases also change the working directory, so each section gets its own
process. Dune runs those processes concurrently within its job limit.

The CLI test still accepts the executable and three fixtures to run the
entire suite. Its Dune action selects the commands, recursion, data, ABI,
and tooling sections. The same case names, assertions, CLI subprocesses,
and external object calls run across those sections.

An instrumented run on macOS 26.4.1 with OxCaml 5.4.0+ox logged the same 97
named cases, 572 launches of `ag2o`, and 85 host `cc` invocations in each
configuration. Temporary wrappers recorded the commands and delegated to
the same executable and Apple Clang 17.0.0. All checks passed.

| Sample | Serial | Concurrent |
| --- | ---: | ---: |
| Initial run | 114.566 s | 12.357 s |
| Adjacent runs on warm artifacts with the same test binary | 27.885 s | 18.432 s |

Host process latency varied between runs. The adjacent warm runs measured
34% lower wall time with the concurrent schedule.
