# Choose the path entry once per scope

[Decision](../../../decisions/2227_projection_scope.md) ·
[Runs](runs.csv) · [Dispatch and audit](events.csv) ·
[Scopes](scopes.csv) · [Previous trial](../2026_12_16_projection_tails/README.md)

## Where to look

Keep the checked projection, path selector, earlier Glue dispatch and
admission parameters fixed. The previous driver checked for a possible
body in `apply_body`, including general function applications. At 100M
on Simulation, 46 scopes created a projection table. All 46 prepared
at least one adjacent plan with the required width and both functions
in the tail. All 46 had an early hit. Hexagon and Sn each created one
table without any such plan. Nat created none.

The [single-worker probe](meter.patch) sampled every 7,933rd successful
body starting with the first. Of 121 samples, 51 passed through the
path evaluator, 57 through lambda unification, and 13 through quotation
or readback. All use the single-closure `instantiate` entry. Test this
observation with complete dispatch counts, since sampling alone could
miss another caller.

| Workload | Lambda applications | Other bodies without a field table | Body attempts | Hits |
| --- | ---: | ---: | ---: | ---: |
| Simulation 100M | 20,429,594 | 4,375,597 | 1,649,378 | 952,778 |
| Hexagon | 20,292,986 | 16,491,123 | 5,814 | 0 |
| Sn | 20,783,041 | 16,599,056 | 8,283 | 0 |
| Nat | 6,344,056 | 2,633,472 | 0 | 0 |

The first column counts `apply_body` entries. Other bodies exclude
variables and the curried branch. Callbacks require a matching outer
shape and an active history. Among early hits at 100M, 913,501 used
the most recent field slot and 39,277 used the previous one.

## Separate the three filters

The new driver leaves `apply_body` alone. Its single-closure entry tests
one nullable history pointer. Until a qualifying plan is prepared the
field table lives in the existing Glue profile. Move the same table
to the active slot on the first positive hint. Clear both locations
on scope exit. Audits use an isolated copy. The new route stores
no callable field or captured environment in checker state.

| Calls into the body rule | Simulation 100M | Hexagon | Sn | Nat |
| --- | ---: | ---: | ---: | ---: |
| Previous general lambda hook | 1,649,378 | 5,814 | 8,283 | 0 |
| Single-closure entry with previous shape test | 1,138,704 | 462 | 674 | 0 |
| Also require consecutive final variables 1 and 0 | 1,012,040 | 29 | 39 | 0 |
| Also wait for a qualifying plan | 1,011,948 | 0 | 0 | 0 |

Moving the hook removes 510,674 probes on the short prefix. The
narrower shape test removes another 126,664. Waiting for a prepared
plan removes 92 more probes there and all remaining
probes on the controls. The scope decision remains a hint even when
the table is later overwritten. The [library](../../../../agda-oxide/jit/eval/projection_inputs.mli)
checks the current plan, globals, solved code and operands before it
enters a frame. A miss can call ordinary instantiation directly.

| Simulation | Attempts before | Attempts after | Misses before | Misses after | Hits in both |
| --- | ---: | ---: | ---: | ---: | ---: |
| 100M | 1,649,378 | 1,011,948 | 696,600 | 59,170 | 952,778 |
| 600M | 11,887,192 | 7,543,763 | 4,733,694 | 390,265 | 7,153,498 |

At 600M this removes 36.54% of attempts and 91.76% of misses. The hit
rate rises from 60.18% to 94.83%. Each early hit still replaces one
later field evaluation. Total field hits remain 11,821,225.

## Whole-checker cost

Use the same syntax and semantics revision (`a00968e4`) in every arm.
Include setup, misses and reuse. Use medians of three processes per
arm except for one pair per comparison at 600M. `base` includes the
older field rule with no early lambda hook. `prev` includes the
previous hook. `active` includes the new entry and the scope hint.

| Input | Base instructions | Previous instructions | Active instructions | vs previous | vs base | Extra bytes vs previous |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Simulation 100M | 168,650,865,526 | 166,981,038,144 | 166,959,769,254 | −0.013% | −1.003% | 768 |
| Simulation 600M | 978,503,224,030 | 966,264,397,943 | 965,988,574,531 | −0.029% | −1.279% | 1,488 |
| Hexagon | 115,424,462,720 | 115,480,165,261 | 115,417,304,863 | −0.054% | −0.006% | 24 |
| Sn | 88,116,865,501 | 88,186,979,711 | 88,128,504,858 | −0.066% | +0.013% | 24 |
| Nat | 18,606,277,895 | 18,620,733,441 | 18,609,806,043 | −0.059% | +0.019% | 32 |

The rule still avoids 2.44% of allocated bytes against `base` at
600M. The new hint and pending slot add a word per table and per
Glue profile respectively. Against `prev` peak RSS rises 0.21% at
100M and falls 2.04% at 600M. The small instruction differences
include code generation and run-to-run variation. The repeatable
change is how often we inspect bodies.

In [one executable](switch.patch), the 100M medians were 168,762,036,133
instructions with body dispatch disabled, 166,963,720,529 with the
entry enabled at field table creation and 166,961,541,640 with the
scope hint. Waiting for a plan changes instructions by just −0.0013%
against early activation with identical allocations. The entry itself
saves 1.07% against the disabled arm.

## Semantics and resource limits

Every Simulation run ends in resource exhaustion (exit 3). The
100M endpoint is `11570 64592 69006 33` and the 600M endpoint is
`11452 64616 69006 0` in origin, solved, metas and pending order.
Hexagon, Sn and Nat complete. Compare status, stdout, non-allocation
`stats` fields, and resource endpoints across matching inputs. All
corresponding field and earlier rule counters agree.

Sample the first and every 997th eligible visit at each entry on the
short prefix and controls. Compare ordinary replay on an isolated
snapshot with both hooks disabled. Check results, fuel, depth, depth
mark and both watch flags. The body audit matched 955 hits and 60
declines. The later field audit matched 736 hits and 375 declines.
The [native tests](../../../../agda-oxide/jit/eval/projection_inputs_test.ml)
also exercise eviction and resource exits. The [Agda model](../../../../agda-oxide/jit/eval/projection_inputs.agda)
proves the schedule given sound current guards.

## Reproduce

Start with the `base` recipe in the [previous trial](../2026_12_16_projection_tails/README.md#reproduce),
including the private Glue, projection and resource probes. Use the same
OxCaml 5.4.0+ox toolchain, macOS arm64, Cubical checkout at
`f92da774dd687f717fd0db4e095768e1b73c7a8f` and a disposable `TREE`.
Update the checker before building any arm. From the checkout root run

```sh
HERE="$PWD/.x/bench/history/2026_12_16_projection_scope"
PREV="$PWD/.x/bench/history/2026_12_16_projection_tails"
LIB=agda-oxide/jit/eval
git diff 6efe7a50 a00968e4 -- agda-oxide/semantics |
  (cd "$TREE" && git apply --no-index -p1)
git archive a00968e4 agda-oxide/syntax | tar -x -C "$TREE"
```

This is `base`. For the two main arms, take a fresh copy of it.
Use `REV=6ccea737 PATCH="$PREV/driver.patch"` for `prev` or
`REV=8d89c4b1 PATCH="$HERE/driver.patch"` for `active`. Then run

```sh
for file in projection_inputs.ml projection_inputs.mli
do
  git show "$REV:$LIB/$file" > "$TREE/$LIB/$file"
done
(cd "$TREE" && git apply --no-index -p1 "$PATCH")
```

Apply these patches in `TREE` using `git apply --no-index -p1`.

* From `prev`, derive `meter` with [meter.patch](meter.patch) and
  `entry` separately with [entry.patch](entry.patch). The latter
  moves the hook and narrows the shape test. It uses the original
  caller-owned frame.
* From `entry`, derive `broad` with [broad.patch](broad.patch) to
  restore the previous shape test. Independently derive `signal`
  with [signal.patch](signal.patch) to wait for the scope hint with
  the caller-owned frame.
* From `active`, derive `switch` with [switch.patch](switch.patch).
  Set `SCOPE=early` to install at table creation, `SCOPE=planned`
  to wait for a qualifying plan or `SCOPE=off` to leave the body
  entry dormant. All three paths run the later projection rule.

Use the [same build and run commands](../2026_12_16_projection_tails/README.md#reproduce)
with `TRIGGER=path` and the root, limit, `SEG`, `DROP` and `SCOPE`
from [runs.csv](runs.csv). Leave empty settings unset. Use `LEFT=count BOUNDS=count` with `SEG=census`. Read allocated bytes from `stats`
and retired instructions and peak RSS from `/usr/bin/time -lp`.
Only compare performance for `SEG=on DROP=on`. Use other rows for
event counts and replay checks.

[events.csv](events.csv) reports `fields`, `bodies`, `samples` and
`route` in order. [scopes.csv](scopes.csv) records `visits` and
zero-based offsets 0–11 and 13–14 of `notes`. The meter walks
the bounded table only for profiling and samples call stacks in
the single-worker executable. No driver code is installed.
