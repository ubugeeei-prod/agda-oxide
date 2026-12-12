# Standalone NON_TERMINATING declarations

Compare Darwin arm64 development builds with OxCaml 5.4.0+ox at
`8afeb129debaad9859d738e7a58a1057e0f5cf69` and with
[the change](../../../decisions/0938_non_terminating_functions.md).
For each [affected standard library v2.4 source](roots.tsv) start a fresh
`agx check --diagnostics compact --include SRC SRC/file`. All 21 previously
stopped at IO/Base.agda:87. Now 12 pass, seven reach later type errors
and two exhaust the checking budget. The paths in the table are relative
to SRC. The [Agda 2.8.0 run](../2026_12_12_package_coverage_9cc34da5/upstream.md)
already covered the sources. Reference, native, cached and projection modes
each checked 67 definitions in IO.Base and rejected conversion through
an imported marked function.

## Equal-output control

In `_build/nonterm_bench.agda` declare module `nonterm_bench` and open
Agda.Builtin.Nat. Repeat this group for suffixes 0 through 191.

```agda
opaque
  held0 : Nat → Nat
  held0 n = suc n
{-# INLINE held0 #-}
seen0 : Nat → Nat
seen0 n = held0 n
```

Time each `agx check --jobs 1` process with `/usr/bin/time -lp`, passing
the file 16 times. Every process reported 384 definitions for each input.
Agda 2.8.0 also checked the file. Discard a warm pair and alternate order
for [nine measured pairs](samples.csv), starting with the changed checker.

| Median | Baseline | Changed |
| --- | ---: | ---: |
| Wall seconds | 0.10 | 0.10 |
| User seconds | 0.08 | 0.08 |
| Peak RSS in bytes | 24,002,560 | 23,855,104 |
| Retired instructions | 1,080,937,639 | 1,088,013,025 |

An initial version split the leading pragma twice and cost 2.18% more
instructions on this control. Reusing the parsed words left a 0.65%
increase. The clock resolution gives no evidence of a speedup.
