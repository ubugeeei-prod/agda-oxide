# Markdown tilde lines in 1Lab

## Package checks

Use 1Lab at `d45acb1d16acb2472ade6f1cfbad4ba00867ad1c`, with its
original `1lab.agda-lib`. Agda 2.8.0 rejects `--quote-metas` on
`src/Prim/Type.lagda.md`. The
[project overlay](https://github.com/the1lab/1lab/blob/d45acb1d16acb2472ade6f1cfbad4ba00867ad1c/support/nix/haskell-packages.nix#L17-L39)
pins Mikan at `2f7dce157928563a52632be23765ae28776c5afe`.
Use its `labHaskellPackages.Mikan.nodebug` with GHC 9.10.3, appending
`-O0` and a 3400 MiB GHC heap limit. Mikan reports Agda 2.9.0.
This is a separate project oracle outside the Agda 2.8.0 smoke suite.

Run `mikan --no-default-libraries src/PATH +RTS -M3400M -RTS` from
the project root. Use one process per path in this order, retaining
ordinary local interfaces between runs. The descriptor and sources
were byte-compared against the pin. All twelve checks succeeded.

| Paths under src | Real seconds in order |
| --- | --- |
| Prim/{Type,Interval,Extension,Kan}.lagda.md | 0.08, 0.14, 0.19, 0.25 |
| Prim/Data/{Bool,Nat,Sigma}.lagda.md | 0.10, 0.20, 0.15 |
| Prim/Literals.lagda.md, 1Lab/Type.lagda.md, Prim/HCompU.lagda.md | 0.19, 0.43, 17.74 |
| 1Lab/Reflection/Marker.agda, 1Lab/Prelude.agda | 47.51, 44.50 |

Run `ag2o check --jobs 1 --diagnostics compact --include src src/PATH`
separately on each of 763 paths. All 173 former lexical errors at
Quiver diagrams moved to a later check. Of these, 149 reached the
unsupported `--quote-metas` option and 24 reached syntax errors.
The other 590 diagnostics stayed byte-identical. All twelve probes
above now stop at `--quote-metas` in reference, cached, native and
projection modes. Coverage stays at 0/763.

## Equal-output comparison

Compare `f7ec5ccd` (A) and the lexer change (B) on an Apple M2 Max
with pinned OxCaml 5.4.0+ox and `-O3`. Use all 537 Markdown paths
that passed lexing on A, sorted by path. Read their source snapshots
once. Before timing, compare the public token streams byte for byte,
including EOF, kinds, byte ranges, lines, columns, spellings,
significant counts and diagnostics. All eight outputs matched. A
preliminary comparison of entire internal storage differed because
the private byte buffers include unused capacity. Only initialized
fields belong in the output comparison.

After a major collection, measure six passes of `Lex.scan_literate`
on the same immutable sources. Check for errors and accumulate token
counts on each pass. Every sample returned 6,529,344 tokens and
allocated 241,835,696 bytes. CPU seconds use `Sys.time` for the
timed scans. RSS from macOS `/usr/bin/time -lp` includes loading
and the output check.

| Run | CPU seconds | Peak RSS in bytes |
| --- | ---: | ---: |
| A | 0.300511 | 26,214,400 |
| B | 0.298544 | 25,788,416 |
| B | 0.308724 | 30,801,920 |
| A | 0.295141 | 27,049,984 |
| B | 0.301956 | 25,853,952 |
| A | 0.297661 | 26,624,000 |
| A | 0.298007 | 28,377,088 |
| B | 0.302262 | 28,360,704 |

Median CPU time increased from 297.834 to 302.109 ms (+1.44%).
Keep the change for compatibility. The scans retain the existing
linear bounds, layer states and source limits.
