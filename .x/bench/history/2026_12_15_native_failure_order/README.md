# First-failure accounting in allocating AOT code

[Decision](../../../decisions/1471_native_first_failure.md) · [Raw samples](samples.csv)

Measure the linked host executable for this checked Agda module.

```agda
module walk where
import Agda.Builtin.Nat as N
open import Agda.Builtin.List using (List; []; _∷_)

build : N.Nat → List N.Nat → List N.Nat
build N.zero acc = acc
build (N.suc k) acc = build k (N._+_ k 1 ∷ acc)

total : N.Nat → List N.Nat → N.Nat
total acc [] = acc
total acc (x ∷ xs) = total (N._+_ acc x) xs

main : N.Nat → N.Nat
main n = total 0 (build n [])
```

Build `agda-oxide/bin/ag2o.exe` with the default Dune profile on an Apple
M5 Pro using OxCaml 5.4.0+ox and Cranelift 0.134.0. Compare
`2d1cae535` with the same revision plus the emitter change. Use
`ag2o build --nat -o walk walk.agda` with the default 1 MiB arena.
Pass 0 through 2,048 as one comma-separated argument to each executable
under `/usr/bin/time -lp`. After the warmup (round zero), run six rounds,
reversing execution order each round.

Each run produced 2,049 lines equal to n(n + 1)/2. Their stdout SHA-256
was `83f5529d91c388c2f459281bbf90490cea9d33d7f555e1c4c91083bc79c1f010`.

| Variant | Median instructions | Median cycles | Median peak bytes |
| --- | ---: | ---: | ---: |
| Baseline | 201,838,873 | 33,212,187 | 1,114,424 |
| First-failure accounting | 205,917,633 | 33,345,760 | 1,114,424 |

The selected allocation now checks the failure state before updating the
arena error flag. Retired instructions increased 2.0%. The cycle median
was 0.4% higher on this shared machine. The measurement covers execution
of the linked executable, including startup and batch output.
