# Successors of matched predecessors without a range check

[Decision 1291](../../../decisions/1291_exact_successor.md) · [Linked samples](linked.csv) · [JIT samples](jit.csv)

## Workload

`sum.agda` adds `N.suc k` to the answer at k, so input n returns
n(n + 1)/2. `older.agda` adds `N.suc (N.suc k)` to the answer at k with
seeds 0 and 1, so it uses the older-only schedule. `control.agda` adds
`k` instead and reads no successor.

```agda
module sum where
import Agda.Builtin.Nat as N

sum : N.Nat → N.Nat
sum N.zero = 0
sum (N.suc k) = N._+_ (N.suc k) (sum k)

main : N.Nat → N.Nat
main n = sum n
```

```agda
f : N.Nat → N.Nat
f N.zero = 0
f (N.suc N.zero) = 1
f (N.suc (N.suc k)) = N._+_ (N.suc (N.suc k)) (f k)
```

`sum` and `control` take the inputs 0 through 4,095, about 8.4 million
loop steps. `older` takes 4,096 through 8,191, about 12.6 million steps.
Every run matched its expected output byte for byte.

## Procedure

Build `agda-oxide/bin/ag2o.exe` with `--profile release` at `6346466d`
(before) and with this change (after) on a loaded Apple M2 Max with
OxCaml 5.4.0+ox and Cranelift 0.134.0. Link each program with
`ag2o build --nat -o`. Warm each executable once, then run eight
rounds before then after and eight in reverse order under
`/usr/bin/time -lp`. Run `ag2o run --nat` six times per configuration
in alternation after one warm run. That command includes checking.
Each cell is a median. CPU times stayed at the 10 ms resolution of
`time` and are omitted.

The host objects shrank from 496 to 488 bytes for `sum` and from 536
to 512 bytes for `older`. The control objects are byte-identical. On
AArch64 the `sum` loop body fell from 25 to 22 instructions.

## Linked executables

| Program | Before | After | Change | Peak memory bytes |
| --- | ---: | ---: | ---: | ---: |
| sum | 230,324,854 | 204,391,404 | −11.26% | 1,065,272 both |
| older | 385,996,625 | 297,297,550 | −22.98% | 1,048,888 both |
| control | 204,459,165 | 204,592,485 | +0.07% | 1,065,272 both |

The table lists instructions retired by the whole process, including
about 12 million for startup, parsing and output.

## JIT through `ag2o run`

| Program | Before | After | Change | Peak memory before | Peak memory after |
| --- | ---: | ---: | ---: | ---: | ---: |
| sum | 275,779,647 | 251,301,709 | −8.88% | 5,702,016 | 5,726,592 |
| older | 427,342,694 | 340,120,040 | −20.41% | 5,939,608 | 5,865,880 |

Peak memory moved by less than 1.3% in either direction.
