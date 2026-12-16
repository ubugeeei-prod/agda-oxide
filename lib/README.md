# Workspace libraries

Language-independent libraries keep their implementation, interface, safe Agda
model, and tests together. Each package exposes a specific contract.

| Library | Responsibility | Public library |
| --- | --- | --- |
| [`alloc`](alloc/README.md) | Owned byte storage and generation-checked allocations | `agx-alloc` |
| `bitset` | Bounded sets of flags packed into machine words | `agx-bitset` |
| [`cranelift`](cranelift/README.md) | Build and verify I64 functions, render CLIF and emit host objects | `agx-cranelift` |
| [`diag`](diag/README.md) | Source ranges, diagnostics, and rendering | `agx-diag` |
| [`hash`](hash/README.md) | Seeded native-word and borrowed byte-range hashing | `agx-hash` |
| [`http`](http/http.mli) | Bounded HTTP/1.1 request heads, responses and server-sent events | `agx-http` |
| [`incremental`](incremental/README.md) | Typed dependency queries and result backdating | `agx-incremental` |
| [`inline_vec`](inline_vec/README.md) | Inline short vectors with immutable spill | `agx-inline-vec` |
| [`int_option`](int_option/README.md) | Reserved-value integer options | `agx-int-option` |
| [`json`](json/README.md) | Bounded parsing and serialization | `agx-json` |
| [`json_rpc`](json_rpc/README.md) | Bounded Content-Length transport and envelopes | `agx-json-rpc` |
| [`mixfix`](mixfix/README.md) | Operator names, fixities, and precedence-climbing resolution | `agx-mixfix` |
| [`nat128`](nat128/nat128.mli) | Checked unsigned arithmetic and radix conversion up to 128 bits | `agx-nat128` |
| [`parallel`](parallel/README.md) | Order-preserving map over domains for portable functions | `agx-parallel` |
| [`sexp`](sexp/README.md) | Bounded, non-recursive reading of S-expressions | `agx-sexp` |
| [`size_change`](size_change/README.md) | Size-change termination over caller-supplied call matrices | `agx-size-change` |
| `static_map` | Bounded perfect-hash construction and borrowed string lookup | `agx-static-map` |
| [`text`](text/README.md) | Validated UTF-8 values and borrowed views | `agx-text` |
| [`text_build`](text_build/README.md) | Reusable, bounded byte-string construction | `agx-text-build` |
| [`text_index`](text_index/README.md) | Bounded byte and UTF-16 position conversion | `agx-text-index` |
| `text_inline` | Inline byte strings with shared immutable spill | `agx-text-inline` |
| [`text_intern`](text_intern/README.md) | Owner-scoped byte spellings and validated text identities | `agx-text-intern` |
| [`text_scan`](text_scan/README.md) | Scalar and word-at-a-time byte search | `agx-text-scan` |
| [`text_source`](text_source/README.md) | Immutable byte snapshots and borrowed ranges | `agx-text-source` |
| [`text_utf8`](text_utf8/README.md) | Byte-level Unicode scalar decoding and encoding | `agx-text-utf8` |
| [`tree`](tree/README.md) | Lossless green/red storage and structural queries | `agx-tree` |
| [`word_select`](word_select/word_select.mli) | Immutable native Boolean selection between two integer words | `agx-word-select` |

The [`proof_prelude`](proof_prelude/README.md) directory holds no OCaml. It
contains Agda lemmas that colocated specifications share through the include
path that verification adds to every specification check.

The [`agda`](agda/README.md) directory holds libraries written in Agda for
Agda users, such as the shared `prelude`. They model no OCaml code. Both
pinned Agda and `ag2o check` check every module.

Runtime libraries use the bundled OxCaml standard library and runtime. Interfaces
that cross domains carry the corresponding portability guarantees. The root
`dune-workspace` connects the packages. Tests and allocation checks stay beside
their implementation.

## Development libraries

| Library | Responsibility | Public library |
| --- | --- | --- |
| `bench` | Timing and allocation measurement | `agx-bench` |
| `cover` | OxCaml coverage regions, instrumentation, and reports | `agx-cover` |
| [`exec`](exec/README.md) | Bounded process execution and temporary directories | `agx-exec` |
| `mirror` | Builds of rewritten sources in a copy of the working tree | `agx-mirror` |
| `mutate` | OxCaml mutation sites and source instrumentation | `agx-mutate` |
| [`snap`](snap/README.md) | Byte-exact snapshot checks and review proposals | `agx-snap` |
| [`test`](test/README.md) | Named suites and assertions | `agx-test` |

The dependency audit keeps development libraries outside the runtime graph.
Project-specific entrypoints, workloads, and compatibility fixtures live under
`.x/`. [Development workspace](../.x/README.md)
