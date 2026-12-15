# Declaration elaboration after separating the recursive driver

Compare `80687b276` with the split on an Apple M5 Pro running arm64
macOS. Build the native `agda-oxide/semantics/elab/declarations_test.exe`
target with OxCaml 5.4.0+ox, one Dune job and the same flags. Keep each
binary, set `AGX_TEST_PROGRESS=1` and use `/usr/bin/time -lp` on a fresh
process for each run. Warm up once per build and then alternate pairs
in both orders.

Each process runs all 57 examples, 3,000 mutual blocks and 3,000 sealed
blocks. Include generation, checking and test reporting. Compare every
62-line output with the original byte for byte. All match, with SHA-256
`4259b3be11fdbeed70657862f92d754fc4e5361d80df49f0e9a792fb26351d70`.

| Median of four measured runs | Original | Split |
| --- | ---: | ---: |
| Wall seconds | 4.79 | 4.47 |
| User CPU seconds | 4.42 | 4.21 |
| Peak resident bytes | 22,495,232 | 22,724,608 |

Median peak resident memory rose by 224 KiB. The highest measured peaks
were 22,757,376 and 22,724,608 bytes respectively. Wall times overlap
and vary with concurrent machine activity. These samples do not
establish a speedup.

[Raw samples](samples.csv) · [Decision](../../../decisions/1628_declaration_elaboration.md)
