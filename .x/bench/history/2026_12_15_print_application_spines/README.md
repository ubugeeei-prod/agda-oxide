# Printing application spines

Compare the release build of `0f95eef82` with that revision plus
[decision 1483](../../../decisions/1483_print_application_spines.md).
Both used the pinned OxCaml 5.4.0+ox and Dune 3.22.2 on an Apple M5 Pro
with macOS 26.4.1.

The [benchmark](print_spines.ml) calls the same core printer used for
navigation types and diagnostics. It builds the terms before timing,
checks the complete expected rendering before warming up and after
measurement, and uses `Sys.time` and `Gc.allocated_bytes`. Each process
warms up for 1,000 renders. Seven process pairs per workload alternate
their order. Each timing and allocation figure is the median per render.

| Workload | Iterations per sample | Output bytes | CPU ns, base → candidate | Managed bytes, base → candidate |
| --- | ---: | ---: | ---: | ---: |
| Plain applications | 80,000 | 433 | 3,663.1 → 3,367.0 | 12,456 → 7,560 |
| Mixfix arguments | 80,000 | 193 | 4,200.4 → 4,023.8 | 15,312 → 13,008 |
| Path arguments | 80,000 | 193 | 3,222.6 → 2,501.5 | 17,040 → 9,552 |
| Closed sort | 1,500,000 | 3 | 41.4 → 39.9 | 384 → 384 |

[All core samples](samples.csv). Build the `print_spines.exe` target in this
directory with `dune build --profile release`. Run it with `plain`,
`mixfix`, `path`, or `leaf` followed by the iteration count.

## Language server control

The source starts with `module render_fixture where`, imports
`Agda.Builtin.Nat using (Nat)`, and has one `postulate` block. This block
declares `T` with sixteen `Nat` arguments and result `Set`, followed by
`f000` through `f319`. Every signature is
`(x : Nat) → T x x x x x x x x x x x x x x x x`.
Each fresh stdio process receives initialize, didOpen for
`file:///render_fixture.agda` at version 1, hover at UTF-16 line 323
column 4, shutdown, and exit. All replies are byte-identical, including
empty diagnostics and the Markdown signature for `f319`.

Two warmup processes per variant precede seven alternating pairs measured
with `/usr/bin/time -lp`. The median retired instructions change from
158,803,300 to 158,445,037, a 0.23% reduction. The median peak RSS is
25,739,264 bytes in both builds. The process measurement includes
startup, document checking, framing, and rendering the hover.

[All language server samples](lsp_samples.csv). Both checkers accept the
source and the [Agda control](print_spines.agda). The checker returns
identical diagnostics for `bad : Nat` with `bad = Set`, and identical
resource diagnostics on the wide source with `--max-steps 0`.
