# Editing sessions through the language server

`./x bench-lsp-session` replays an editing session on a real file through
`ag2o lsp` over its stdio transport and times what an editor waits for.
This record gives the first baselines and the effect of reading waiting
messages ahead ([decision 2306](../../../decisions/2306_lsp_read_ahead.md)).

## Method

Both servers were built with `dune build --profile release --build-dir
_build_release agda-oxide/bin/ag2o.exe` on a dedicated Blacksmith Testbox
(`blacksmith-32vcpu-ubuntu-2404`, 32 AMD EPYC vCPUs, Ubuntu 24.04, Linux
6.6.141 x86-64; load average below 2.2). The baseline is `d793aa238` with
the benchmark of `ae4ddab39`; the change is `e77733dcf`, which read ahead
through its own buffer on standard input. On `main` the same rule reads the
queue that the CLI's editor reader thread fills (decision below); a burst
measured on a small file still publishes two versions instead of eight. One benchmark
binary drove both. For each of three standard library modules, at the
pinned fixture, with `--include` its `src` directory, each build ran one
session of `--runs 10 --warmup 1`, in the order baseline then change, and
the whole sequence ran twice. Each session is a fresh server process.
[`samples.csv`](samples.csv) holds every measured sample.

| Metric | What is timed |
| --- | --- |
| `startup` | Spawning the server to its `initialize` reply (one process per sample) |
| `open` | `didOpen` to its diagnostics, with cold imports |
| `keystroke_end`, `keystroke_middle` | Inserting a blank line at the end, or before the middle declaration, to that version's diagnostics |
| `typing_end` | Mean per character of typing `ag2oBench : Set₁` / `ag2oBench = Set` at the end, each keystroke to its diagnostics |
| `burst_end` | Eight keystrokes sent without waiting, to the last version's diagnostics; the detail is how many versions were published |
| `edit_then_hover` | A keystroke and a hover sent together, to the hover reply |
| `hover`, `symbols`, `semantic_tokens` | The request to its reply on a checked document |
| `rss_*` | `VmRSS` after `initialize` and after `didOpen`, and `VmRSS` and `VmHWM` at the end of the session |

All three modules check without errors at both revisions: the diagnostics
were empty after opening, after each blank line, and once each typed
declaration was complete.

## Results

Medians of 20 samples in milliseconds, baseline → change. Memory is the
end of each session in MiB, both rounds.

| Metric | `Data/Nat/Properties` (2,504 lines) | `Data/Bool/Properties` (890) | `Data/List/Properties` (1,752) |
| --- | ---: | ---: | ---: |
| `startup` | 4.12 → 4.14 | 4.28 → 4.32 | 4.24 → 4.43 |
| `open` (2 samples) | 254 → 269 | 154 → 158 | 450 → 462 |
| `keystroke_end` | 49.7 → 53.3 | 17.8 → 17.7 | 103.8 → 104.7 |
| `keystroke_middle` | 49.7 → 51.2 | 18.0 → 18.1 | 103.2 → 125.7 |
| `typing_end` | 100.7 → 101.1 | 35.0 → 34.9 | 233.2 → 233.3 |
| `burst_end` | **444.5 → 105.8** | **155.0 → 37.5** | **1,029.0 → 234.2** |
| versions published per burst | 8 → 2 | 8 → 2 | 8 → 2 |
| `edit_then_hover` | 56.0 → 59.2 | 17.6 → 19.6 | 133.3 → 112.3 |
| `hover` (32 samples) | 0.01 → 0.01 | 0.01 → 0.01 | 0.01 → 0.01 |
| `symbols` | 0.50 → 0.49 | 0.22 → 0.24 | 0.36 → 0.35 |
| `semantic_tokens` | 5.83 → 5.55 | 1.40 → 1.37 | 6.23 → 5.72 |
| RSS idle | 19 / 19 → 19 / 19 | 19 / 19 → 19 / 19 | 19 / 19 → 19 / 19 |
| RSS after open | 104 / 104 → 104 / 104 | 72 / 72 → 72 / 72 | 139 / 139 → 139 / 139 |
| RSS at the end | 277 / 277 → 279 / 279 | 168 / 168 → 177 / 177 | 439 / 438 → 434 / 434 |
| Peak RSS | 289 / 290 → 292 / 292 | 177 / 177 → 180 / 180 | 451 / 451 → 450 / 450 |

A burst of eight keystrokes now waits for the check that was running when it
began and one check of the last version: 4.2 to 4.4 times faster. The
server checks the first keystroke before the others arrive, so two versions
are published. A single keystroke takes the same path as before, with one
extra check that no change is deferred. Its medians are within the spread of
the two rounds except `keystroke_middle` on `Data/List/Properties`, 22% slower
in both rounds of the change, and `edit_then_hover` on the same file, which
performs the same edit and check and is 16% faster. Neither difference
follows from the code that runs, and both measure one check of the same
text; a later record should resolve them with more rounds.

## Where a keystroke goes

The server never rereads the file or its imports after opening: the editor
import cache restores the checked imports. A `perf record -e cpu-clock`
profile of a `Data/List/Properties` session (`--runs 3`, 27,561 samples in
the server) attributes 28% of the server's time to the garbage collector
(`do_some_marking` 12.8%, `oldify_one` 7.3%, `pool_sweep` 4.2%,
`oldify_mopup` 2.0%, `caml_modify` and `caml_initialize` 1.6%), and most of
the rest to checking the root's declarations again (`Eval`, `Unify`,
`Scope`, termination). Forking the restored import state, `Term.fork`, is
0.42%. A recheck redoes every declaration of the root, and typing costs
about twice a blank-line keystroke because error recovery checks the file
again after blanking the incomplete declaration. Resident memory after
editing settles at about three times the memory after opening. It does not
grow with the number of edits: an earlier session with 5 runs per metric
ended at 292 MiB on `Data/Nat/Properties` and 444 MiB on
`Data/List/Properties`, against 277 and 439 MiB after 10, so it is
collector headroom rather than retained versions.

The collector's headroom is already a fair trade. One session of the
changed server on `Data/List/Properties` per setting (`--runs 5`), with
`OCAMLRUNPARAM=o=…` reaching the server:

| `space_overhead` | `keystroke_end` ms | `typing_end` ms | RSS at the end MiB |
| ---: | ---: | ---: | ---: |
| 60 | 120.8 | 254.5 | 410 |
| 120 | 106.0 | 215.7 | 569 |
| 200 | 101.2 | 205.0 | 742 |
| runtime default | 104.7 | 233.3 | 434 |

Lowering it saves 6% of memory for 15% more time per keystroke, and raising
it buys at most 5% for 30% to 70% more memory, so the server keeps the
runtime's default.
