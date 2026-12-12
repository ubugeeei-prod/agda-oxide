# Skipping gaps between variable arguments

Compare ff0fa3d9 and [the suffix change](../../../decisions/0897_environment_gaps.md)
using the pinned OxCaml 5.4.0+ox development build on Darwin arm64.
Eval was built with `-O3 -zero-alloc-check all`.

## Package checks

Run `agx check --jobs 1 --include ROOT PATH` in fresh processes using
Cubical b150186d or the standard library 2a5a0dec src directory as ROOT.
Alternate build order and discard a warm-up pair per module. Require
zero exit status, no diagnostics and the exact output
`checked PATH (N definitions)` with a newline. Wall time includes launching
and collecting `/usr/bin/time -lp` which supplies user CPU time, peak
resident bytes and retired instructions. Concurrent builds affect wall
time. Small differences need caution.

Medians of the [final pairs](checks.csv)

| Module | N | Pairs | Wall ms | User CPU s | Peak RSS change | Instructions change |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Cubical.Foundations.Cubes.Subtypes | 24 | 7 | 947.549 → 942.632 | 0.92 → 0.92 | −0.03% | −0.05% |
| Cubical.Foundations.Cubes.Dependent | 18 | 7 | 260.682 → 262.446 | 0.24 → 0.24 | +0.15% | −0.18% |
| Data.Nat.Properties | 2099 | 7 | 386.414 → 382.085 | 0.35 → 0.35 | −0.03% | −0.03% |
| Data.Rational.Solver | 59 | 3 | 7841.578 → 7740.299 | 7.70 → 7.64 | −0.24% | −0.56% |

Rational.Solver had disjoint instruction ranges and a 1.29% lower median
wall time, with one slower pair. On Dependent the median wall time rose
0.68% and median peak RSS rose 80 KiB. The three smaller checks showed
no change in median user time at the timer's 10 ms resolution.

## Native suffix probe

Link ff0fa3d9 Eval as Before and the candidate as Eval in one native
probe. Reuse a list of distinct VLit values. Cycle from zero to the
maximum gap, calling drop_variables and asserting physical identity
between the head of the returned suffix and the corresponding value
in an independent array. Use a full major collection before each batch
and alternate order. Discard one warm-up pair and measure seven pairs.
The [samples](probe.csv) include iteration counts. The median CPU time
per call uses Sys.time and includes the assertion. Gc.allocated_bytes
reported the same 80 measurement bytes per batch throughout.

| Environment length | Maximum gap | Before ns | After ns |
| ---: | ---: | ---: | ---: |
| 1 | 0 | 2.948 | 2.747 |
| 512 | 0 | 2.921 | 2.753 |
| 512 | 3 | 6.676 | 5.254 |
| 512 | 15 | 17.003 | 7.853 |
| 512 | 127 | 114.994 | 53.501 |
| 512 | 511 | 435.760 | 138.671 |

## Trials

An [index-first Term.lookup](lookup.csv) handled short indices separately
and skipped eight cells on larger indices. Subtypes wall time rose 2.95%
and instructions rose 0.02%. Leave Term.lookup unchanged.

A [suffix trial](late_reset.csv) checked for four cells before considering
zero. Rational.Solver retired 0.44% fewer instructions, Subtypes 0.13%
more. The [native probe](late_reset_probe.csv) found 14.97% more CPU
time for a zero gap on the 512-element environment. Preserve the direct
zero-offset return.

## Step boundaries

Both builds accepted this module at 581 steps. Changing the module name to
wrong_gap and the expected 11 to 10 produced identical type errors at
602 steps. At one step below each threshold both builds reported resource
exhaustion. Agda 2.8.0 with `--no-libraries --double-check` confirmed
acceptance and rejection.

```agda
module gaps where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality

data Fields : Set where
  fields : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Fields

shuffle : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Fields
shuffle a b c d e f g h i j k l = fields l a g g k l e

test : shuffle 1 2 3 4 5 6 7 8 9 10 11 12 ≡ fields 12 1 7 7 11 12 5
test = refl
```
