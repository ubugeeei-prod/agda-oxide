# Inferring a blocked type family

Ag2O checked all 22 definitions in the unchanged
`Cubical/Homotopy/EilenbergMacLane/Base.agda` at f92da774 under
the default limits in reference, native, cached and projection modes.
Agda 2.8.0 accepted it with the upstream flags. With the
[previous 758 modules](../2026_12_14_connected/README.md) checked
again in the same build, this confirms 759 of 1,257 (60.38%).
Run `ag2o check --jobs 1 --diagnostics compact --include ROOT ROOT/Cubical/Homotopy/EilenbergMacLane/Base.agda`.

The [change](../../../decisions/1151_blocked_calls.md) affects the
type checker only in lossy mode. Build 640 is f888cbae.

The reduced Eilenberg–Mac Lane example uses a family `F p n` that
inspects a natural number. The type of `pt` is stuck on an implicit
argument. Keeping the original call lets lossy unification infer the
index both when the expected family is stuck on a variable and when
it reduces at zero or successor. Build 640 left the index unsolved
in all three examples. Build 648 checked all three.

Agda 2.8.0 with `--double-check` and all four Ag2O evaluators in 648
also agreed on both endpoint computations and on arguments projected
from a pair. They rejected the generic example with lossy unification
disabled, a different family, a wrong index and an index projected
from the wrong pair. Projecting the result of a blocked function
remains a separate case. These reduced examples do not count toward
library coverage.

## Equal-output controls

Use the [blocked family test](../../../../agda-oxide/semantics/elab/declarations/pragmas_test.ml)
with `--safe --lossy-unification`. Keep the imports and the definitions
of `P`, `F` and `pt` once. Supply enough arguments for both builds to
check the same input.

* For [blocked.agda](blocked.csv), name the module `blocked`. Use
  `test p n = pt {n = n}` with the point parameter still implicit.
  Repeat the three declarations `test`, `atZero` and `atSuc` in that
  order, suffixing their names and references with 0 through 255.
* For [applied.agda](applied.csv), name the module `applied`. Use the
  two definitions whose result types are `F p zero` and `F p (suc n)`.
  Supply `pt {zero} {p}` and `pt {suc n} {p}` respectively. Repeat
  `atZero` and `atSuc` in that order with suffixes 0 through 383.

Agda accepted both generated files with double checking. Each Ag2O
process reported 771 definitions. Run
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact FILE` on
Apple Silicon with the pinned compiler. After one warmup pair per
input, alternate the order for seven measured pairs. Other checks
ran concurrently. The table reports medians.

| Input | Build | Wall s | User s | Peak RSS bytes | Instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Variable | 640, baseline | 0.03 | 0.03 | 21,889,024 | 241,498,261 |
| Variable | 648, retained calls | 0.03 | 0.02 | 21,905,408 | 241,218,045 |
| Zero and successor | 640, baseline | 0.03 | 0.02 | 21,954,560 | 212,102,700 |
| Zero and successor | 648, retained calls | 0.03 | 0.02 | 21,954,560 | 211,991,565 |

Wall time matched at the displayed precision. Peak memory increased
by 16 KiB for the variable input and stayed unchanged for the other.
The instruction counts differed by less than 0.12% on both controls.
