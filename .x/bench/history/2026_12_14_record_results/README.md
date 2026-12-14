# Record results of tail loops

[Decision 1324](../../../decisions/1324_record_loops.md) · [Samples](samples.csv)

Before this change both backends refused a recursive helper returning a
record. `pairs.agda` returns both accumulators from one tail loop.
`twice.agda`, which the backends already compiled, runs two tail
loops, each returning one of the words.

```agda
walk : Pair → N.Nat → Pair
walk (a , b) N.zero = b , a
walk (a , b) (N.suc n) = walk (N.suc a , N._+_ b a) n

combine : Pair → N.Nat
combine p = N._+_ (fst p) (N._*_ (snd p) 1000000)

main : N.Nat → N.Nat
main n = combine (walk (0 , 7) n)
```

Build `agda-oxide/bin/ag2o.exe` with `--profile release` on top of
`35d009bd` on a loaded Apple M2 Max with OxCaml 5.4.0+ox and Cranelift
0.134.0. The inputs are 0 through 2,047, the most two loops allow within
the step budget, and every run matched the reference byte for byte.
Linked executables ran eight alternating rounds in each order under
`/usr/bin/time -lp`, and `ag2o run --nat` six alternating runs. Each
cell is a median.

| Program | Object bytes | Linked instructions | `ag2o run` instructions | `ag2o run` peak bytes |
| --- | ---: | ---: | ---: | ---: |
| pairs | 616 | 88,988,666 | 122,965,626 | 5,783,948 |
| twice | 752 | 120,498,801 | 159,359,126 | 5,824,932 |

One loop returning a pair retired 26.15% fewer instructions linked and
22.84% fewer through `ag2o run` than two loops. The continuation copies
the two final words after the loop exits.
