# Benchmark module aliases

Compare the benchmark tools at `7ca405bf9` before and after naming
their local module aliases. Both builds used the pinned OxCaml compiler
and native flags on arm64 macOS. The LSP commands used one fixed
`ag2o` executable for both variants. Each pair alternated in ABBA order.

| Workload | Iterations per command | Paired mean instructions |
| --- | ---: | ---: |
| Closed multiplication | 60,000 | +0.09% |
| Prepared indexed call | 80,000 | −0.87% |
| Nonempty vector tail | 12,000 | +0.54% |
| LSP range edit, warmed | 30 | −0.73% |
| LSP disk imports, warmed | 20 | +0.58% |

The JIT commands agreed on allocations, retained heap words, and their
projection and native counts. The LSP commands agreed on all payload byte
columns and disk import counts. Their first measurements averaged −8.00%
and +2.09% in instructions. The first reference edit process had a
7.33-second elapsed time, compared with 0.03–0.14 seconds for the other
three runs. Four additional warmed pairs for each LSP workload show
variation across process runs.

The executable text sections are both 4,403,336 bytes and have different
hashes. The LSP benchmark library's inferred interface matches byte for
byte. The fixture commands and benchmark workload list also produced
identical output.

[Initial samples](samples.csv) · [Warmed LSP samples](warm_lsp.csv) · [Executable text](native_text.csv) · [Decision](../../../decisions/1886_benchmark_module_aliases.md)
