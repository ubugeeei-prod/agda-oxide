# Booleans as words in natural functions

[Decision 1317](../../../decisions/1317_boolean_words.md) · [Samples](samples.csv)

Before this change both backends refused any `Bool` in a natural
function. `boolean.agda` selects with a Boolean helper. `natural.agda`
encodes the same flag as a natural, which the backends already
compiled.

```agda
pick : Bool → N.Nat → N.Nat → N.Nat
pick true a b = a
pick false a b = b

main : N.Nat → N.Nat
main n = pick (N._<_ n 2048) (N._*_ n n) (N._+_ n 1)
```

```agda
pick : N.Nat → N.Nat → N.Nat → N.Nat
pick N.zero a b = b
pick (N.suc _) a b = a

main : N.Nat → N.Nat
main n = pick (N._-_ 2048 n) (N._*_ n n) (N._+_ n 1)
```

Build `agda-oxide/bin/ag2o.exe` with `--profile release` on top of
`ddad81a6` on a loaded Apple M2 Max with OxCaml 5.4.0+ox and Cranelift
0.134.0. The inputs are 0 through 4,095, and every run matched the
expected output byte for byte. Linked executables ran eight alternating
rounds in each order under `/usr/bin/time -lp`, and `ag2o run --nat`
six alternating runs. Each cell is a median.

| Program | Object bytes | AArch64 lines | Linked instructions | `ag2o run` instructions |
| --- | ---: | ---: | ---: | ---: |
| boolean | 448 | 29 | 19,539,057 | 57,481,214 |
| natural | 480 | 36 | 19,240,656 | 57,604,740 |

The Boolean comparison replaces a truncated subtraction and its borrow
mask, so the object is 32 bytes smaller. The linked Boolean program
retired 1.55% more instructions in the whole process and the JIT command
0.21% fewer. Startup, parsing and printing dominate both totals. Peak
memory was 1,048,888 bytes linked and 5.5 MB for `ag2o run` in both.
