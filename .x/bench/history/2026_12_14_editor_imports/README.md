# Editor rechecks that restore checked imports

[Decision 1361](../../../decisions/1361_editor_import_reuse.md) ·
[Baseline without reuse](../2026_12_14_editor_latency/README.md)

The time from a `textDocument/didChange` to the published diagnostics, with
and without restoring the checked leading imports. The baseline is
`5944c71e1`, the parent of the first reuse commit; the candidate is
`6f43a03c1`. Both are release builds of OxCaml 5.4.0+ox on arm64 macOS.

The import-heavy workload is `lib/agda/markdown/markdown/site.agda`
(795 lines, 31 KB, 164 definitions), which imports 20 modules of the
Markdown and prelude libraries, 31 modules in all. Its imports alone take
about 0.9 s of its 1.0 s `ag2o check` on an idle host, within the editor's
1M-step budget. `unify.agda` repeats the earlier workload: it imports only
embedded builtin modules, which cost a few milliseconds.

The edits are those of the baseline: a trailing space added and removed on
the ninth line (start) or the fourth line from the end (end), five changes
per run. On `site.agda` the ninth line is in the comment above the module
header; on `unify.agda` it is one of the imports.

- **Native** runs `ag2o lsp --include lib/agda/markdown --include
  lib/agda/prelude` as a subprocess. A Node.js 26 client sends framed
  messages over stdio and times each change until the matching
  `publishDiagnostics`. Peak memory is the server's maximum resident set
  from `/usr/bin/time -l`.
- **Wasm** loads the playground's `agx_worker.bc.wasm.js` into Node.js 26
  and calls it as the browser worker does. Peak memory is the Node.js
  process's maximum resident set. The worker reads no files, so it checks
  `unify.agda` and `builtins_example.agda`, a module importing 27 embedded
  builtin modules, including reflection, with 40 small functions.

Each row is the median over five interleaved rounds of each run's median
change; min and max are over those run medians.

## Host load

Other lanes were building on the same 10-core host throughout: the load
average stayed between 45 and 73. Absolute times are several times the
baseline record's (Wasm `unify.agda` took 0.5–1.7 s per change rather than
0.17–0.19 s). Compare the paired columns, not the absolute values.

## Native

| Workload | Edit | Baseline open | Candidate open | Baseline change | Candidate change | Baseline peak | Candidate peak |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `site.agda` | start | 6,086 ms | 7,716 ms | 4,869 ms (2,153–5,241) | 88 ms (30–180) | 75 MiB | 51 MiB |
| `site.agda` | end | 3,377 ms | 5,847 ms | 6,008 ms (2,466–11,198) | 62 ms (27–142) | 74 MiB | 51 MiB |
| `unify.agda` | start | 134 ms | 116 ms | 217 ms (102–470) | 372 ms (133–544) | 50 MiB | 51 MiB |
| `unify.agda` | end | 223 ms | 102 ms | 354 ms (140–627) | 281 ms (155–642) | 49 MiB | 52 MiB |

An earlier three-round run at load average 45–55, against `da7ecbbc9`
and a candidate that keyed prefixes by raw bytes, gave the same picture
with less inflation: `site.agda` changes took 1,230–1,295 ms without reuse
and 27–33 ms with it; `unify.agda` changes took 75–87 ms and 99–107 ms.

Opening `site.agda` checks its imports and records the checkpoint; every
change restores it. Recording adds a fork of the checkpoint to the open,
which the lighter run could not separate from noise (opens of 1,271 and
1,268 ms).

## Wasm

| Workload | Edit | Baseline open | Candidate open | Baseline change | Candidate change | Baseline peak | Candidate peak |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `unify.agda` | start | 963 ms | 1,376 ms | 898 ms (632–1,712) | 670 ms (543–1,389) | 250 MiB | 251 MiB |
| `unify.agda` | end | 1,681 ms | 964 ms | 847 ms (518–1,487) | 867 ms (470–1,680) | 250 MiB | 249 MiB |
| builtins example | start | 225 ms | 158 ms | 55 ms (14–114) | 27 ms (14–103) | 98 MiB | 100 MiB |
| builtins example | end | 151 ms | 156 ms | 17 ms (16–40) | 30 ms (20–63) | 99 MiB | 99 MiB |

Every Wasm difference is within the run-to-run spread on this host.

## Reading

- On the import-heavy file, a keystroke rechecks in tens of milliseconds
  instead of one to several seconds: only the root's own 164 definitions
  are checked again. The peak resident set falls by about a third, since
  the imports are no longer elaborated again on each change.
- With builtin imports only, as in the playground, there is nothing to
  save: the import prefix costs a few milliseconds either way, and the
  differences in the `unify.agda` rows are within the host's noise.
- The candidate kept the warm results identical to cold ones in the unit,
  language-server, and workspace tests listed in the decision record.
