# Finish a proof directory before reusing its slot

Agda can write local interfaces when a source imports other modules, so the
verifier runs at most one check at a time in each directory. It admits new
directories in descending order of their remaining source count. Returning a
partly checked directory to the end of the queue lets small directories
interleave with it. The larger directory can then finish on the critical path
after its checks have spent substantial time waiting between sources.

After a successful check, start the next source in the same directory. A slot
becomes available to another directory once the current directory is complete.
The verifier retains the same process limit, proof arguments, progress and
success-stamp handling, and failure cleanup for running checks.

## Measurement

On an Apple M5 Pro with the pinned OxCaml 5.4.0+ox and Agda 2.8.0, run
`verify proofs --no-cache --agda <traced pinned agda>` with
`AGX_PROOF_JOBS=8` against `81426c556` and the scheduler change. The Agda
wrapper delegates the original arguments and output streams to pinned Agda.
It records each child's start, duration, exit status, and argument vector.
The order below is the actual sample order. The Markdown directory was the
last to finish in each run. Its waiting time is the sum of the gaps between
its 19 sequential checks.

| Scheduler | Elapsed (s) | User (s) | System (s) | Markdown elapsed (s) | Markdown waiting (s) |
| --- | ---: | ---: | ---: | ---: | ---: |
| Queue after each source | 206.69 | 522.03 | 22.06 | 206.583 | 25.020 |
| Finish the directory | 109.15 | 504.21 | 20.11 | 109.071 | 0.115 |
| Finish the directory | 95.99 | 453.75 | 14.92 | 95.589 | 0.095 |
| Queue after each source | 115.34 | 460.29 | 17.53 | 114.555 | 12.774 |

Each sample ran the same 263 exact Agda argument vectors to exit 0 across 92
directories. All summaries reported 184 safe specifications, 73 library
modules, and six foreign modules. The recorded intervals had at most eight
Agda children simultaneously and at most one per directory. Host load varied
across the samples. These times cover the proof phase in isolation. The
end-to-end full check also includes overlapping native and audit work.

The verifier test uses one worker and two directories. It asserts that both
sources in the larger directory check before the other directory begins.
