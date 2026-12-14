# Small records as tuples of words

[Decision 1322](../../../decisions/1322_small_records.md) · [Samples](samples.csv)

Before this change both backends refused any record in a natural
function. `pairs.agda` returns a pair from both arms of a split and
projects it. `scalar.agda` computes the same words with two natural
helpers.

```agda
record Pair : Set where
  constructor _,_
  field
    fst : N.Nat
    snd : N.Nat
open Pair public

divmod : N.Nat → Pair
divmod n = N.div-helper 0 9 n 9 , N.mod-helper 0 9 n 9

swap : Pair → Pair
swap (a , b) = b , a

order : N.Nat → Pair
order N.zero = 0 , 0
order (N.suc k) = swap (divmod (N.suc k))

main : N.Nat → N.Nat
main n = N._+_ (fst (order n)) (N._*_ (snd (order n)) 1000)
```

Build `agda-oxide/bin/ag2o.exe` with `--profile release` on top of
`41029ef3` on a loaded Apple M2 Max with OxCaml 5.4.0+ox and Cranelift
0.134.0. The inputs are 0, 1,000,003, …, 4,095 × 1,000,003, and every
run matched the expected output byte for byte. Linked executables ran
eight alternating rounds in each order under `/usr/bin/time -lp`, and
`ag2o run --nat` six alternating runs. Each cell is a median.

| Program | Object bytes | Linked instructions | `ag2o run` instructions | `ag2o run` peak bytes |
| --- | ---: | ---: | ---: | ---: |
| pairs | 488 | 21,473,760 | 60,641,301 | 5,955,992 |
| scalar | 488, identical | 21,430,018 | 59,023,540 | 5,808,524 |

The record program's object is byte-identical to the scalar one, so the
0.20% linked difference is run-to-run variation. Checking and lowering
the record cost 2.74% more instructions and 2.5% more peak memory in
`ag2o run`.
