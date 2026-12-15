# Left path openings in Glue comparisons

The [guarded opening](../../../../agda-oxide/jit/eval/glue_opening.mli)
saves work when one plan is used repeatedly. **Withhold the broad
lambda hook.** The default checker only shares the stuck continuation
and the operand readiness interface with this experiment.

## Where the cost changes

On Cubical `f92da774`, stop `Relation/Binary/Order/Woset/Simulation`
after installing meta 68856. The [survey](survey.patch) starts just
after installation 68820 in this retry. The earlier Glue transport
and transport prefix rules are active. After 4,096 steps of inspection,
select a left variable application with a six-argument Glue type on
the right and no active observer. Require ordinary opening reuse to
be safe. The right has already been evaluated.

| Selected left openings | Count | Logical steps | Bound calls | Bound steps |
| --- | ---: | ---: | ---: | ---: |
| 17 steps | 440 | 7,480 | 0 | 0 |
| 30 steps | 8,899 | 266,970 | 0 | 0 |
| At least 128 steps | 3,210 | 2,930,818 | 38,520 | 329,812 |
| Total | 12,549 | 3,205,268 | 38,520 | 329,812 |

Every expensive opening made twelve `variable_bound` calls. The path
expression cost 2,694,544 steps and applying its body cost 497,695.
Earlier Glue hits inside these openings charged 742,755 steps. Bound
and nested costs overlap the path costs. Never sum these columns.

Look back up to 64 selected events for the closest match in the same
inspection, with identical left code and environment by pointer, binder
level and erasure. Of 10,089 matches, 589 took a different number of
steps. **All 589 signed differences matched the signed difference in
bound steps.** In that subset, evaluating the path expression changed
cost 586 times, applying the body 88 times and the nested Glue total
33 times. Only 501 differences were fully explained by the path
expression alone. These are observations about this interval.
Sharing an environment does not establish a reusable cost.

## How much a hit can save

The [fixture](opening_cost.ml) opens a 12-slot closure 262,144 times,
varying the fresh point within a group. The first opening in each
active group runs normally and prepares the next call. This includes
setup, live evaluation and a checksum of the face. No conversion,
candidate search or admission runs in this fixture. The two modes
agreed on the checksum, fuel (98,427,125 remaining) and depth (zero)
within each group size. [Three pairs](fixture.csv) per size gave these
medians. Peak RSS was 12,337,152 bytes at each median.

| Calls per plan | Ordinary instructions | Active instructions | Change | Ordinary bytes | Active bytes |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 1,926,320,935 | 2,370,345,226 | +23.05% | 673,199,456 | 723,531,104 |
| 4 | 1,922,974,137 | 1,786,811,551 | −7.08% | 673,199,456 | 629,159,264 |
| 32 | 1,921,963,844 | 1,616,758,427 | −15.88% | 673,199,456 | 601,634,144 |
| 1,024 | 1,921,759,214 | 1,593,186,148 | −17.10% | 673,199,456 | 597,824,864 |

## Cost after earlier rules

[Whole processes](runs.csv) on the same prefix, three runs per
setting in rotating order, one binary. Earlier rules stay on.
Allocation uses `Gc.allocated_bytes`. RSS is in bytes. Counts include
startup, imports, inspection and conversion.

| Left hook | Median instructions | Change | Median allocated bytes | Median peak RSS |
| --- | ---: | ---: | ---: | ---: |
| Off | 160,251,107,513 | — | 25,382,342,248 | 491,438,080 |
| Always attached | 160,307,180,471 | +0.035% | 25,376,599,528 | 482,082,816 |
| Local trial | 159,975,612,407 | −0.172% | 25,382,295,912 | 476,659,712 |

The always attached rule saved 5,742,720 allocated bytes across
the check. Treat the small instruction movements as inconclusive.
The [counters](observations.csv) explain why. Across 168 nonempty
starts it reached 3,211,405 dispatches, passed 26,363 initial filters,
prepared 1,047 plans and hit 20,638 times, including 1,766 expensive
openings. The 2,211,652 logical steps charged on hits include all
live work. They are not an estimate of the saving.

At the existing price of 5 units per hit, 1 per miss and 32 per start,
even crediting every hit and ignoring extra replacements gives
`6 × 20638 − 3211405 − 32 × 168 = −3092953`. These are policy units.
The local run uses the existing 1,024-entry windows. It reached 86,547
dispatches and hit 267 times, with 75 drops and no keeps. A short
or interrupted observation cannot justify a keep. Replacing an earlier
rule starts a new trial. The broad hook has no deployment evidence.

### Correctness and controls

In separate audit processes, snapshot the pre-opening state with
private bound, line and capture arrays. Replay the ordinary left
opening on a hit, with a fresh evaluation cache and earlier Glue
observation disabled on the copy. Compare the structural value,
remaining fuel, depth, line count, solved and meta counts, and the
pending list by identity. Continue the real conversion once. All
20,638 hits with earlier rules and 21,894 without agreed. These
single-worker checks use TrustedEval. Replay overhead is excluded
from the timings above.

All fixed prefixes spent 91,844,288 logical steps at origin 11459
with 64,459 solutions, 68,888 metas and 32 pending entries.
They deliberately exited 3. With no cutoff, Simulation exhausted
the 100,000,000-step budget at origin 11570 with 64,475 solutions,
68,889 metas and 33 pending entries. The unrestricted hook hit
22,094 times there. Neither series supplies a successful check
or history for another check.

The completed controls Woset, Subst and Hexagon returned 0 with
matching output, zero hits and unchanged allocation in the two
uninstrumented driver settings. Hexagon reached 1,463 dispatches
and passed no initial filter. Its single active run used 0.021%
more instructions and 18,612,224 more peak RSS bytes. The [ordinary
CLI comparison](cli.csv) measures just the common evaluator change
on `19926b81`. Three runs per setting gave median instruction changes
of +0.242%, +0.020%, +0.017% and −0.100% in the same order with
Simulation last. Compare only like modules and builds. Other builds
and checks may overlap these measurements.

## Reproduction

Use the pinned OxCaml 5.4.0+ox switch, release profile and one checker
worker on macOS. Use the system process counters for instructions
retired and maximum resident set size. Take the sources added with
this report for the new rule and fixture.

```sh
dir=.x/bench/history/2026_12_15_glue_openings
dune build --root . --profile release -j 4 "$dir/opening_cost.exe"
/usr/bin/time -lp "_build/default/$dir/opening_cost.exe" active 4
```

Repeat in fixture.csv order with `ordinary` and `active`. Compare
stdout before reading the allocation on stderr.

For the private driver, prepare the [group archive](../2026_12_15_shared_history/README.md#reproduction)
through `group.patch` on `fc4db09c`. Take two copies of `b58f38fd`
as the newer frontend. In each copy use the following three-way
update for `agda-oxide/bin/{ag2o.ml,dune}` and
`agda-oxide/semantics/core/{dune,term.ml,eval.ml,unify.ml}`.
`$base` is a clean `fc4db09c` archive, `$group` is the instrumented
archive and `$f` is the relative path. Also copy
`agda-oxide/bin/eval_trial.ml` from the group archive.

```sh
git merge-file --theirs "$f" "$base/$f" "$group/$f"
```

Apply [survey.patch](survey.patch) to the first copy with `git apply`.
The `opening` fields give total cost, bound calls, bound steps,
path expression, applied body and nested Glue steps. The `delta`
fields give distance, total difference, bound difference, path,
body and nested differences, all current minus previous.

In the second copy take `agda-oxide/jit/eval` from this report.
Use the common change from the same revision to preserve the previous
driver's hooks. In the source repository, export it with the following
command, substituting the revision containing this report.

```sh
git diff 19926b81 "$report" -- agda-oxide/semantics/core/eval.ml
```

Apply the diff and [trial.patch](trial.patch) to the second copy.
The two measurement patches are alternatives. Both are restricted
to disposable single-worker drivers. For the CLI comparison use a
clean `19926b81` archive with and without just the common change.

```sh
dune build --root . --profile release -j 4 agda-oxide/bin/ag2o.exe
TRIAL=peak ROUTING=old ACTIVE=0 STRIDE=0 SEED=0 FAMILY=off RESIDUAL=off \
WIDTH=1024 SAVING=5 SETUP=32 CUT=64459 LEFT=on LOCAL=0 /usr/bin/time -lp \
  _build/default/agda-oxide/bin/ag2o.exe check --jobs 1 --eval-mode native \
  --diagnostics compact --max-steps 100000000 --include "$UPSTREAM" \
  "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

Use `$UPSTREAM` for the Cubical checkout. Vary `CUT`, `TRIAL`
(earlier), `LEFT`, `LOCAL` and the module according to runs.csv.
`LEFT=count` adds counters and `LEFT=audit` also runs the differential
check. The `left` line matches observations.csv after the run label.
The last `stats` field is allocation in bytes. For the clean CLI omit
all driver settings. Keep the command line and module paths unchanged.
