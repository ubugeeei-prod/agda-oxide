# The infoview bridge on the language server's I/O path

`ag2o lsp` runs every session through the infoview bridge
([2293](../../../decisions/2293_universal_infoview.md)): each editor body
is parsed once by the bridge and handed to `Lsp.handle`, which used to parse
it itself. The first version also moved reading the editor to a separate
thread for every session, so that pages could be served beside it.

The LSP I/O benchmark (`.x/bench/lsp_io.ml` through `collect.mjs`, 31
samples after warmup, release builds, `blacksmith-32vcpu-ubuntu-2404`)
measured the CI runs of the parent commit and of the reader-thread version.
Two Testbox runs on the same runner class measured the final version, which
reads the editor on the session thread until the loopback server starts.

| Workload | Baseline `fcf01820c` p50 | Reader thread `c319434e9` p50 | Session thread, run 1 p50 | Session thread, run 2 p50 |
| --- | ---: | ---: | ---: | ---: |
| `stdio_4k` | 0.0127 | 0.0131 | 0.0092 | 0.0093 |
| `stdio_256k` | 0.149 | 0.176 | 0.157 | 0.161 |
| `edit_full_256k` | 0.185 | 0.237 | 0.247 | 0.198 |
| `edit_range_256k` | 0.073 | 0.071 | 0.078 | 0.083 |
| `outline_512` | 0.287 | 0.312 | 0.306 | 0.306 |
| `imports_disk` | 0.095 | 0.094 | 0.090 | 0.093 |
| `imports_overlay` | 0.058 | 0.064 | 0.063 | 0.063 |

Wall times in milliseconds. The two runs of one build differ by up to 25%
on `edit_full_256k`, so only the 256 KiB rows of the reader-thread version
suggested a cost (about 30 to 50 µs at p50), which matches one thread
handoff per message. A session without the infoview no longer pays it: it
reads, handles and writes on one thread as before. A session with the
infoview hands each message to the session thread once the server runs.

[Baseline samples](baseline_fcf01820c.csv) ·
[Reader-thread samples](reader_thread_c319434e9.csv)
