# Free categories over graphs and quivers

[717 earlier files](../2026_12_13_iterative_pairs/README.md) and
three additional files bring Cubical f92da774 to at least
720 of 1,257 files (57.28%). All sources under Cubical and the
library options match the Git archive at that revision.

| Path under Cubical/Categories/Instances/Free | Definitions |
| --- | ---: |
| Category/Base.agda | 53 |
| Category/Quiver.agda | 51 |
| Category.agda | 0 |

Agda 2.8.0 checked the three originals. Run
`ag2o check --jobs 1 --include ROOT --diagnostics compact FILE`
in reference mode for the individual counts. A module importing
all three also passed in reference, cached, native and projection
modes at the default limits. The third file re-exports Base.
CategorySolver.Solver still fails on line 43.

## Equal-output control

The baseline at b87ad344 rejects the first unit path. To measure
the overhead on existing code, repeat the following module with
suffixes 0 through 255 under `--safe --cubical`, importing
Agda.Builtin.Bool, Agda.Builtin.Cubical.Path and Agda.Primitive.Cubical.

```agda
module Control0 where
  data Pair : Bool → Bool → Set where
    pair : (x y : Bool) → Pair x y
  data T : Set where
    a b : T
    line : a ≡ b
  copy : T → T
  copy a = a
  copy b = b
  copy (line i) = line i
```

Measure the reference CLI with `/usr/bin/time -lp`, one worker
and compact diagnostics on Apple Silicon. Warm both builds once
then alternate order for [eight pairs](pairs.csv). The 1,792
definitions gave identical output. Median instructions rose by
0.11% with [indexed paths](../../../decisions/1123_indexed_paths.md).

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| b87ad344 | 0.02 | 0.02 | 21,954,560 | 265,600,162 |
| Indexed paths | 0.02 | 0.02 | 21,962,752 | 265,889,282.5 |
