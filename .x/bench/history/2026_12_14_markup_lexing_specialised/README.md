# The lexer specialised on the markup flag

The first markup lexer checked the mode stack before every token
([markup lexing](../2026_12_14_markup_lexing/README.md)). Now `scan` runs the
mode-aware `scan_one` only while the leading pragmas can still enable
markup. After them, a source without `--html-syntax` runs the Agda scanner
`scan_agda` alone, which is the scanner from before markup. The literate scanner
makes the same choice for each token by testing the two flags.

Three scanners were compiled into one release executable with the pinned OxCaml
5.4.0+ox and `-O3`: the lexer before markup (`before`), the first markup lexer
(`markup`), and this one (`specialised`). The input is the 149 `.agda` files
under `lib/agda` and `agda-oxide` joined: 1,900,422 bytes and 739,714 tokens. All
three produced the same token count. Each of 60 rounds measures a batch of
10 scans per scanner, in an order that rotates every round, and records
processor time per scan. The host was shared, with a load average of 48 to 77
during the two runs, so the table compares within rounds.

| Run | before median ms | markup median ms | specialised median ms | markup / before, median (quartiles) | specialised / before, median (quartiles) |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 23.483 | 24.486 | 23.629 | 1.0426 (1.0350–1.0493) | 1.0055 (0.9959–1.0116) |
| 2 | 23.640 | 24.669 | 23.746 | 1.0436 (1.0297–1.0573) | 1.0010 (0.9891–1.0127) |

The first markup lexer was 4.3% to 4.4% slower in both runs, with both
quartiles above 1. The specialised lexer's median ratio is 1.0055 and 1.0010.
Its quartiles straddle 1, so it costs nothing measurable. Neither allocates
per token. Keep the [samples](samples.csv).
