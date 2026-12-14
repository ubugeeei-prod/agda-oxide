# Boolean splits inside primitive recursion

[Decision 1335](../../../decisions/1335_boolean_fold_splits.md) · [Samples](samples.csv)

Before this change both backends refused `fold.agda`, which splits on a
Boolean inside the step. `foldpick.agda` selects with a helper instead,
which the backends already compiled. It computes both arguments of the
helper on every step.

```agda
f : Bool → N.Nat → N.Nat
f b N.zero = 0
f true (N.suc k) = N._+_ (N.suc k) (f true k)
f false (N.suc k) = N._*_ 2 (f false k)

main : N.Nat → N.Nat
main n = N._+_ (f true n) (f false n)
```

```agda
f b (N.suc k) = pick b (N._+_ (N.suc k) (f b k)) (N._*_ 2 (f b k))
```

Build `agda-oxide/bin/ag2o.exe` with `--profile release` on top of
`22dcb018` on a loaded Apple M2 Max with OxCaml 5.4.0+ox and Cranelift
0.134.0. The inputs are 0 through 2,047, and every run printed the
triangle numbers byte for byte. Linked executables ran eight alternating
rounds in each order under `/usr/bin/time -lp`, and `ag2o run --nat`
six alternating runs. Each cell is a median.

| Program | Object bytes | Linked instructions | `ag2o run` instructions | `ag2o run` peak bytes |
| --- | ---: | ---: | ---: | ---: |
| fold | 704 | 118,179,347 | 154,474,542 | 5,685,608 |
| foldpick | 752 | 145,319,669 | 182,280,146 | 5,742,964 |

The split retired 18.68% fewer instructions linked and 15.25% fewer
through `ag2o run`. A fold whose Boolean split comes before the
recursion position, called with a literal, emits a 488-byte object
identical to the same fold without the Boolean.
