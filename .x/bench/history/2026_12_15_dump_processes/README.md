# Dump runner processes

Use the 1,400 fixtures, snapshots and dev ag2o executable from
`19926b81b` with OxCaml 5.4.0+ox and Dune 3.22.2 on an Apple M5 Pro.
In a disposable Dune root containing just the dump checks, swap the
prebuilt runner and generated rules. Use `AGX_TEST_PROGRESS=1` and
`dune build -j 4 --no-buffer --force --cache=disabled @.x/fixtures/dumps/runtest`.
Measure the command with macOS `time -lp`.

| Run | Runner processes | Wall s | User s | System s | Max RSS bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| Original 1 | 4,200 | 68.72 | 35.13 | 68.35 | 229277696 |
| Grouped 1 | 1,400 | 23.82 | 20.29 | 57.19 | 186499072 |
| Grouped 2 | 1,400 | 54.68 | 27.35 | 98.58 | 189349888 |
| Original 2 | 4,200 | 49.84 | 34.48 | 63.72 | 228294656 |
| Original 3 | 4,200 | 39.96 | 29.50 | 84.96 | 236093440 |
| Grouped 3 | 1,400 | 34.75 | 25.17 | 87.98 | 184877056 |

All six runs passed the same 4,200 checks. The 8,400 lines of progress
and results sorted with `LC_ALL=C` had SHA-256
`c3326e689dc8939e7542ee7f972ade84570711242e3cafb343cf3dba2eef25c4`.
Other builds ran concurrently. Median wall time fell from 49.84 to
34.75 seconds, but the second pair took 4.84 seconds longer and system
CPU time rose in the last two pairs. The change removes 2,800 runner
launches while keeping all 4,200 ag2o processes.
