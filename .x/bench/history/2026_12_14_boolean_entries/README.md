# Nat → Bool entries

[Decision 1320](../../../decisions/1320_boolean_entries.md) · [Samples](samples.csv)

`even.agda` returns a Boolean. `evenn.agda` computes the same parity
as the natural 1 or 0. Before this change both backends refused the
Boolean entry.

```agda
even : N.Nat → Bool
even N.zero = true
even (N.suc N.zero) = false
even (N.suc (N.suc n)) = even n

main : N.Nat → Bool
main n = even n
```

Build `agda-oxide/bin/ag2o.exe` with `--profile release` on top of
`6fc1afe7` on a loaded Apple M2 Max with OxCaml 5.4.0+ox and Cranelift
0.134.0. Both host objects are the same 488 bytes, byte for byte. Link
each with `ag2o build --nat -o` and run the inputs 4,096 through 8,191,
about 12.6 million loop steps, eight alternating rounds in each order
under `/usr/bin/time -lp`. The Boolean executable printed `true` and
`false`, the natural one 1 and 0, each matching its reference.

| Program | Object bytes | Linked instructions | Peak memory bytes |
| --- | ---: | ---: | ---: |
| Boolean entry | 488 | 306,575,080 | 1,048,888 |
| natural entry | 488, identical | 309,526,196 | 1,048,888 |

The Boolean executable retired 0.95% fewer instructions. It prints each
result with `puts` instead of formatting a number.
