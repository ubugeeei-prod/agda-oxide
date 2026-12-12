# Reusing the environment tail across arguments

Compare `dd2d1c5d` with [the new spine walk](../../../decisions/0852_application_environment.md).
Use the pinned OxCaml 5.4.0+ox Dune development build on Darwin arm64
and the pinned standard library source directory. Launch fresh
`agx check --jobs 1 --include "$src" "$path"` processes, alternate order,
and discard one warm-up pair per workload. Require exit status zero
and the exact same output including path and definition count in each
pair. The wall time includes launching `/usr/bin/time -lp`, which
supplied peak resident bytes and retired instruction counts. Other
builds and measurements ran concurrently.

## Medians of the [final pairs](times.csv)

| Module | Definitions | Pairs | Elapsed ms | Peak resident bytes | Retired instructions |
|---|---:|---:|---:|---:|---:|
| Data.Nat.Properties | 2,099 | 7 | 431.515 → 415.456 | 97,058,816 → 96,485,376 | −3.01% |
| Data.Nat.Solver | 59 | 7 | 535.891 → 513.887 | 111,706,112 → 111,525,888 | −3.16% |
| Data.Rational.Solver | 59 | 5 | 10,625.890 → 8,596.113 | 333,512,704 → 333,611,008 | −14.65% |

Median rational solver time fell 19.10%. Median peak resident bytes
rose 0.03%. Both natural number controls took less time.

An [earlier trial](internal_signature.csv) passed the initial cursor
directly from both callers. It reduced rational solver instructions
by 15.62%. On Data.Nat.Solver the median wall time rose 0.16% and
peak resident bytes rose 0.03%. Keep the existing calling convention
so the initial state is defined in one place. The earlier trial and
the final build overlapped for part of their measurements.

## Check the budget boundary

Both builds checked the following file at 552 steps. Replacing the
last two arguments of the expected result by `1 2` led to identical
type errors in both builds at 573 steps. Each run reported resource
exhaustion one step below the respective boundary. Agda 2.8.0 with
`--double-check` confirmed acceptance and rejection.

```agda
module Spine where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
data Args : Set where
  args : Nat → Nat → Nat → Nat → Nat → Nat → Args
pass : Nat → Nat → Nat → Nat → Nat → Nat → Args
pass u v w x y z = args u v w x y z
twist : Nat → Nat → Nat → Nat → Nat → Nat → Args
twist u v w x y z = pass v v x (suc z) u w
test : twist 0 1 2 3 4 5 ≡ args 1 1 3 6 0 2
test = refl
```
