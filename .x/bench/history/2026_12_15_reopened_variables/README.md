# Reopening shared applications in sparse solutions

On the Cubical Woset Simulation prefix through installation 64,496,
the ordinary checker retired **21.33% fewer instructions**, allocated
**18.64% fewer bytes** and used **58.88% less peak RSS**. At that
point it had used **92,812,089 steps** instead of 109,569,720. The
input still exhausts the default 100M-step budget.

## How the work changed

The [previous study](../2026_12_15_solution_retention/README.md)
found a 267 MiB solution. The [opening trace](original.csv) observed
the unwrapped body of each of five solutions by physical identity at
entry to `Eval.eval`. In the original 100M-step run, the body of
68902 appeared four times, each with eight arguments. Each evaluation
made 42 nested evaluator calls and used zero steps. The returned
value reached 35,008,105 words. Most of the syntax was still inside
closures. Counting the outer applications alone missed the cost of
reading those closures into new solutions.

A sparse read under a binder can reopen the same lambda with a new
environment prefix of bare rigid variables. The [new rule](../../../decisions/1424_reopened_variables.md)
recognizes a matching prefix above an identical tail before evaluating
the application body again. Only previously completed reads in the
same table qualify. Sharing the returned syntax also preserves the
code identity used by later openings.

| Meta | Old installed words | New installed words | Original visits on the same input | New visits |
| ---: | ---: | ---: | ---: | ---: |
| 68897 | 214,054 | 202,234 | 42,326 | 40,642 |
| 68898 | 555,529 | 519,747 | 112,656 | 107,485 |
| 68865 | 1,153,817 | 677,757 | 224,366 | 135,427 |
| 68901 | 6,859,710 | 1,427,026 | 1,347,996 | 287,008 |
| 68902 | 35,007,950 | 4,459,107 | 6,856,512 | 896,881 |

[Installed sizes](installs.csv) compare separate executions, including
any changes to earlier solutions. Each count measures the graph
reachable after wrapping and evaluation, with eight bytes per word.
Graphs can overlap. The largest shrank from 267.09 to 34.02 MiB.

[Visit counts](reads.csv) compare the two readers on each **same
incoming value** from the new execution. The observer forked the
state at the start of the sparse read, used the old guard there and
compared both returned terms structurally, including binder and
projection metadata. All five matched, as did depth on return.
Forks get fresh caches, so their tick columns are diagnostic only.
The [23 observed reopenings](reopen.csv) also compared the original
body on a fork with the new body in the actual incoming environment.
Each pair agreed on structural value, ticks and depth. Neither
instrumented execution contributes to the cost comparison.

## Two matched checkpoints

[Comparison 1](totals.csv) uses three processes per binary in order
old, opt, opt, old, old, opt with both private EvalJIT hooks disabled.
A [stop probe](cut.patch) interrupted the driver after installing meta
68893 at origin 11459 with 64,496 solutions, 68,925 metas and 32
pending constraints. Count steps before inducing the stop. Both
executions had a ceiling of 180M steps and reached the checkpoint.
The table gives medians, including setup and lookup work.

| Metric | Original | Reopened variables | Change |
| --- | ---: | ---: | ---: |
| Steps | 109,569,720 | 92,812,089 | −15.29% |
| Retired instructions | 223,408,508,341 | 175,744,444,576 | −21.33% |
| Allocated bytes | 35,544,041,424 | 28,918,208,752 | −18.64% |
| Peak resident bytes | 1,080,655,872 | 444,366,848 | −58.88% |

Comparison 2 stopped one installation earlier at meta 68857 with
a 100M ceiling. The first opening of 68902 had already occurred.
Steps through this point fell from 75,393,624 to 73,436,715 and
instructions fell 13.31% in a single pair. Between the checkpoints
the checker used 34,176,096 and 19,375,374 steps respectively, a
43.31% reduction. This interval includes conversion and retries.
The counters do not attribute all the savings to evaluating the
solutions themselves.

Comparison 3 allowed each driver to exhaust 100M steps. The
original stopped at origin 11459 with 64,495 solutions. The new
driver reached origin 11570 with 64,512 solutions. These totals
cover different work.

Comparison 4 repeats the later checkpoint with the two private
EvalJIT hooks enabled. A single pair retired 207,955,958,779 and
161,790,112,024 instructions respectively, a 22.20% reduction.
On the new evaluator the enabled run used 7.94% fewer instructions
than the median with both hooks off. In a separate 100M-step
`verify` run all 1,030,921 prefix hits and 166,611 Glue hits
matched ordinary execution. The installed checker uses neither hook.

## Guard selection and regressions

The [probes](probes.csv) use the same early checkpoint. Comparing
one level for application bodies (`app1`) left 14,780,350 words in
the largest graph. Comparing eight (`app8`) left 4,459,107. Allowing
four levels and nested lambda bodies (`chain4`) left 5,642,341.
A wider guard covering non-variable bodies (`rigid24`) saved only
6,932 more steps over the entire prefix than `app8`. The `env24`
pilot also crossed arbitrary identical values and saved a further
292,278 steps. Choose the smaller domain of bare variables and
application bodies. These samples do not establish an optimal bound.

The earlier broad leaf experiment changed the work on reopening.
For meta 68865 the first differing lookup was zero-based visit
7,806, at level 12 with 28,933,573 steps remaining. A variable
body became a hit because its code was now shared. Reading it
normally cost zero. The hit cost one step. Such hits rose from
5,352 to 9,341, exactly accounting for the change from 42,857 to
46,846 ticks in this assignment. The new guard leaves variable
bodies on the previous policy. New application hits can still
change step consumption.

Comparison 5 retains the [capturing search](local_search.patch)
pilot (`new`). Lifting the search and checking zero allocation
saved 165,890,048 allocated bytes at the early checkpoint and
168,484,352 at the later one. The later pilot retired slightly
fewer instructions than the final median.

## Other Cubical roots

Comparison 6 uses the [same roots](../2026_12_15_eval_jit_warmup/README.md#fixed-budget-comparison)
with `TRIAL=off`. Hexagon, Woset and Subst completed with
byte-identical standard output. Four exhausted roots agreed on
origin, solutions, metas and pending constraints. Equal counters
alone can conceal a different amount of progress within a retry.

| Root | Pairs | Instructions | Allocated bytes | Peak RSS |
| --- | ---: | ---: | ---: | ---: |
| GroupPath (g) | 1 | +0.217% | −0.774% | −3.047% |
| Hexagon (h) | 1 | +0.169% | −3.541% | +0.224% |
| Pentagon (p) | 3 | +0.311% | −2.890% | −7.073% |
| Woset (b) | 1 | −0.353% | 0.000% | +0.091% |
| Subst (s) | 1 | −0.081% | 0.000% | −1.286% |
| DistLatticeSheaf/Base (c) | 1 | −0.029% | −0.172% | −0.367% |
| Reachability (q) | 1 | −0.422% | −0.225% | −4.111% |

The first Pentagon pair showed a 1.31% instruction increase.
The table uses medians after two additional pairs. Other inputs
have only a single pair. Small instruction differences and process
RSS on a shared host warrant caution.

## Reproduction

Use disposable archives of `9d01b7ee` (old) and `2a1e4669` (opt).
Apply the same four [private driver patches](../2026_12_15_eval_jit_warmup/README.md#reproduction)
in order, without the older library overlay. Use the pinned Cubical
checkout, OxCaml 5.4.0+ox, Dune release profile and one native worker
on macOS arm64. The example uses the later cutoff, with `UPSTREAM`
set to the Cubical root. Rebuild after changing any patch.

```sh
git apply "$BENCH/cut.patch"
dune build --root . --profile release -j 3 agda-oxide/bin/ag2o.exe
CUT=64496 TRIAL=off /usr/bin/time -lp _build/default/agda-oxide/bin/ag2o.exe \
  check --jobs 1 --eval-mode native --diagnostics compact \
  --max-steps 180000000 --include "$UPSTREAM" \
  "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

Set `BENCH` to this directory before applying the patch. Each
[timed row](totals.csv) reports the driver mode and maximum steps.
Set `CUT` to the solved count for rows with a last installation.
Use zero otherwise. For comparison 5 apply the local search patch
to opt as well. The `stop` line includes the fuel left before
interruption and the installed meta. Exit 3 denotes a diagnostic
interruption for those rows and natural exhaustion otherwise.
Completed rows leave unknown step counts blank. Rerun opt with
`CUT=0 TRIAL=verify` and a 100M limit for the EvalJIT audit.

Use separate driver copies **without the cutoff patch** for these
diagnostics. Run Woset Simulation with 100M steps and `TRIAL=off`.
The filters and meta numbers are specific to the pinned prefix.
Allow extra memory for full graph measurements and structural checks.

* Apply [openings.patch](openings.patch) to old. Join `open` and
  `close` by ID. The entry depth precedes the eval call. The
  enclosing meta is −1 outside an observed opening.
* Apply [audit.patch](audit.patch) to opt. The `read` and `reopen`
  lines give the columns of the corresponding CSV files. The second
  reader uses a fresh fork and the previous environment policy.
  The audit keeps both terms for later comparison. A mismatch
  aborts the run. The measured run used a 150-second CPU limit.
* Apply [pilots.patch](pilots.patch) to old. Split the pilot labels
  into `SHARE` (letters) and `LIMIT` (digits). This observer stops
  at 64,495 installations. Join the `base24` and audit `solution`
  lines by solved count, origin and meta to reproduce installs.csv.
* For the first differing hit, apply the prior [broad](../2026_12_15_solution_retention/broad.patch)
  and [solution](../2026_12_15_solution_retention/solutions.patch)
  patches to old, then [events.patch](events.patch). Compare
  `SHARE=base` and `SHARE=broad`. Each `event` gives a zero-based
  visit, remaining steps, level, input kind, hit and hash. Kind 6
  is a variable-body lambda. Each `hist` line gives the meta,
  visits, 16 miss counts and 16 hit counts in kind order. Hashes
  help align events and never establish equality.
