# Lists in a bounded arena

[Decision 1338](../../../decisions/1338_native_inductive_data.md) · [Samples](samples.csv)

The second slice of inductive data in native code. Before this change
both backends refused any constructor with fields. `walk.agda` builds the
list `[0, …, n − 1]` with an accumulator and sums it in a second tail
loop. `natural.agda`, which the backends already compiled, sums the same
numbers in one tail loop without a list.

```agda
build : N.Nat → List N.Nat → List N.Nat
build N.zero acc = acc
build (N.suc k) acc = build k (k ∷ acc)

total : N.Nat → List N.Nat → N.Nat
total acc [] = acc
total acc (x ∷ xs) = total (N._+_ acc x) xs

main : N.Nat → N.Nat
main n = total 0 (build n [])
```

Build `agda-oxide/bin/ag2o.exe` with `--profile release` on top of
`f293d454` on a loaded Apple M2 Max with OxCaml 5.4.0+ox and Cranelift
0.134.0. The inputs are 0 through 2,047, the most the two loops allow
within the step budget, and every run matched n(n − 1)/2 byte for byte.
Linked executables ran eight alternating rounds in each order under
`/usr/bin/time -lp`, `ag2o run --nat` six alternating runs and each
executable five runs on the single input 0. Each cell is a median. The
arena is the default 1 MiB.

| Program | Object bytes | Linked instructions | One input | `ag2o run` instructions | Linked peak bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| walk | 808 | 194,273,374 | 13,997,179 | 239,098,362 | 1,098,040 |
| natural | 480 | 59,469,488 | 14,287,158 | 95,515,591 | 1,032,504 |

After subtracting the single-input run, the list program retired
180,276,195 instructions over 4,192,256 loop steps, 43.0 per step, and the
natural loop 45,182,330 over 2,096,128 steps, 21.6 per step. A list step
allocates a cell with predicated stores and advances the arena top, or
tests a tag and loads two fields. The linked peak grew by 64 KiB, the
pages of the static arena the longest list touched.

## Unchanged programs

The same build and one at `origin/main` emitted byte-identical objects for
all 45 non-allocating programs of the earlier measurements in this
history, from Fibonacci and division to records, enumerations and
Boolean folds. Only a program that allocates or loads takes the arena
argument.
