# Recursion through irrelevant arguments

[Decision 1315](../../../decisions/1315_irrelevant_recursion.md) · [Carried-state samples](carried_state.csv)

Before this change both backends refused recursive helpers with an
irrelevant argument. Compare each with the same program without it:

```agda
record ⊤ : Set where
  constructor tt

count : N.Nat → .⊤ → N.Nat → N.Nat
count a _ N.zero = a
count a p (N.suc n) = count (N.suc a) tt n

sum : .⊤ → N.Nat → N.Nat
sum _ N.zero = 0
sum p (N.suc k) = N._+_ (N.suc k) (sum p k)
```

Build `agda-oxide/bin/ag2o.exe` with `--profile release` on top of
`fe8cc955` on a loaded Apple M2 Max with OxCaml 5.4.0+ox and Cranelift
0.134.0, and emit each program with `ag2o build object --nat`.

| Program | First version | Final version | Without the argument |
| --- | ---: | ---: | ---: |
| `count` tail loop | 488 bytes | 480 bytes, identical | 480 bytes |
| `sum` fold | 488 bytes, identical | 488 bytes, identical | 488 bytes |

The first version carried the placeholder as a word of loop state.
Linked with `ag2o build --nat -o` and run on 0 through 4,095 under
`/usr/bin/time -lp`, eight alternating rounds in each order, the tail
loop retired 203,270,366 instructions against 194,850,912 without the
argument, 4.32% more. Peak memory was 1,048,888 bytes for both. The
final version keeps only relevant arguments in the loop state, and its
object is byte-identical to the program without the argument. A fold
already kept a fixed irrelevant argument out of its state.
