# Enumerations as odd words

[Decision 1338](../../../decisions/1338_native_inductive_data.md) · [Samples](samples.csv)

The first slice of inductive data in native code. Before this change
both backends refused any datatype other than `Nat` and `Bool`.
`light.agda` steps a three-constructor `Light` through a tail loop.
`lightn.agda` encodes the light as the natural 0, 1 or 2, which the
backends already compiled.

```agda
data Light : Set where
  red amber green : Light

next : Light → Light
next red = green
next green = amber
next amber = red

cycle : Light → N.Nat → N.Nat → N.Nat
cycle l acc N.zero = N._+_ acc (duration l)
cycle l acc (N.suc n) = cycle (next l) (N._+_ acc (duration l)) n
```

Build `agda-oxide/bin/ag2o.exe` with `--profile release` on top of
`e5c37820` on a loaded Apple M2 Max with OxCaml 5.4.0+ox and Cranelift
0.134.0. The inputs are 0 through 4,095, and every run matched the
reference byte for byte. Linked executables ran eight alternating rounds
in each order under `/usr/bin/time -lp`, and `ag2o run --nat` six
alternating runs. Each cell is a median.

| Program | Object bytes | Linked instructions | `ag2o run` instructions | `ag2o run` peak bytes |
| --- | ---: | ---: | ---: | ---: |
| light | 560 | 389,321,716 | 393,359,053 | 5,800,320 |
| lightn | 568 | 396,950,658 | 403,676,825 | 5,816,728 |

Each case tests a constructor word for equality, where the natural
encoding descends through nested zero tests and predecessors. The
enumeration retired 1.92% fewer instructions linked and 2.56% fewer
through `ag2o run`.
