# Record arguments in loops

[Decision 1324](../../../decisions/1324_record_loops.md) · [Samples](samples.csv)

Before this change both backends refused a recursive helper with a
record argument. `pairfib.agda` carries two accumulators in a pair.
`natfib.agda` carries the same two as naturals.

```agda
record Pair : Set where
  constructor _,_
  field
    fst : N.Nat
    snd : N.Nat

sum : Pair → N.Nat → N.Nat
sum (a , b) N.zero = N._+_ a b
sum (a , b) (N.suc n) = sum (N._+_ a (N.suc n) , N._+_ b 1) n
```

Build `agda-oxide/bin/ag2o.exe` with `--profile release` on top of
`13ce8a0e` on a loaded Apple M2 Max with OxCaml 5.4.0+ox and Cranelift
0.134.0. The inputs are 0 through 4,095, and every run matched
n(n + 1)/2 + n byte for byte. Linked executables ran eight alternating
rounds in each order under `/usr/bin/time -lp`, and `ag2o run --nat`
six alternating runs. Each cell is a median.

| Program | Object bytes | Linked instructions | `ag2o run` instructions | `ag2o run` peak bytes |
| --- | ---: | ---: | ---: | ---: |
| pairfib | 536 | 337,436,600 | 357,814,130 | 5,702,016 |
| natfib | 536, identical | 338,058,670 | 357,927,473 | 5,652,900 |

The record loop's object is byte-identical to the natural one, so its
loop state holds the same two words. The instruction differences are
run-to-run variation.
