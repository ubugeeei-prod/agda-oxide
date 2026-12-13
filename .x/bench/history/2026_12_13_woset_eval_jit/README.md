# Native evaluation of a Woset projection chain

In an isolated checker, generate an evaluator for one repeated expression
inside the first large assignment in Woset.Simulation. A fixed reducer
was fastest at the 40M cut. [Keep the compiler experimental](../../../decisions/1019_woset_eval_jit.md).
All runs stop at the step limit with status 3. These measurements cover
progress inside an incomplete check.

## Where the steps go

Use ebbd76da, the workspace OxCaml 5.4.0+ox, release builds on macOS
arm64 and one worker. Use the unmodified Cubical file at
f92da774dd687f717fd0db4e095768e1b73c7a8f. The first full-context
renaming of meta 69116 at origin 11776 (Simulation.agda, line 694)
starts after 4,936,989 steps on this revision. Keep `--eval-mode cached`
throughout so the existing Boolean selector stays off.

The [opening profile](../2026_12_13_jit_attribution/README.md) charged
all nested work to the outer opening. In the new [profile](layers.csv),
subtract the steps of recursive calls to `Eval.eval` on both return and
exception. Classify each nested call by the opening that led to it. Sum
only the exclusive column. This partition also includes top-level calls
outside the two opening sites. A variable body can skip `eval` entirely.

| Cap | Assignment steps | In recursive calls | Variable-bound visits | Case body entries |
| ---: | ---: | ---: | ---: | ---: |
| 8M | 3,063,011 | 94.69% | 1,149,154 | 1,144,164 |
| 20M | 15,063,011 | 94.66% | 5,632,417 | 5,638,543 |
| 40M | 35,063,011 | 94.66% | 13,101,306 | 13,129,989 |

At 40M, variable-headed openings account for 16,396,507 inclusive
steps. Only 2,795 remain outside recursive calls. Compiling the outer
dispatch alone would leave almost all of that work. The site counters
record successful ticks for variable bounds, case bodies, path applications
and transport. The last two operation counters record entries to
`apply_body` and `project`. Steps measure semantic work, not CPU cycles.

The [selected sites](sites.csv) use physical syntax identity in 4,096
buckets of 16 slots. Full buckets contribute to the miss row. They
do not affect the layer totals. There were 118,144,952 calls to `eval`
at 40M. One application of `Simulation._≺_` occurred 2,792,142 times.
Its body `WosetStr._≺_ … (str … x)` also runs through other callers.
The field and `str` sites each ran 2,792,503 times. One different
`primTransp` site spent 6,186,639 of its 6,371,609 exclusive steps
visiting bounds.

## The generated operation

Scope the diagnostic to this one renaming and the installed four-binder
body at global 5686. These numbers select a measurement site. The
recognizer inspects the actual case trees, projections, bound variables
and ten implicit operands. The first seven visits run normally. On the
eighth, lower the operation to a short sequence that evaluates the
current operands in order, invokes the two projections, charges the
body steps and performs the depth checks, including the partial
application of Σ.snd. The original caller applies surplus arguments.
The plan avoids intermediate argument lists and a temporary partial
application. It retains every implicit operand evaluation.

Guard each use by body identity, current helper trees, call plans,
visibility, absent builtins, inactive rewriting and absent operand
capture. A miss returns to ordinary evaluation. Supply the current
environment on every call. The generated source contains kernel calls
and numeric operands, with no Agda text, solution or captured value.
The experiment never installs the interrupted solution.

## Cost of execution and generation

Run the [four variants](timing.csv) in the same diagnostic executable.
Base leaves the trial disabled. Plan interprets the instructions. Fixed
implements the sequence directly in OxCaml with the observed operand
and field slots. JIT emits OxCaml from the sequence on demand. A loader
thread compiles one private native plugin and loads it with Dynlink
while the evaluating worker waits. Each process owns at most one such
entry. All variants use the same loader setup.

Use fresh processes, discard round zero and rotate each variant through
all four positions. Check the error, meta, origin, number solved, depth,
fuel, fallback counts and successful materialization before recording
a row. The trial counts dispatches, including the interrupted operation.
The table gives separate medians in seconds. Warm CPU covers
the remainder of the assignment after preparation through exhaustion,
including renaming. Base starts at assignment entry. CPU excludes the
compiler subprocess. Wall includes startup, imports, compilation, loading
and teardown. Allocation counts OCaml heap bytes in the checker process.

| Variant | 8M wall | 40M wall | 40M warm CPU | 40M allocated GB |
| --- | ---: | ---: | ---: | ---: |
| Base | 1.078 | 4.716 | 3.953 | 19.056 |
| Plan | 1.052 | 4.708 | 3.917 | 17.469 |
| Fixed | 1.059 | 4.591 | 3.817 | 17.201 |
| JIT | 1.496 | 5.052 | 3.845 | 17.202 |

At 40M the median **within-round** changes from base were −3.12% warm
CPU and +6.68% wall for JIT, and −3.34% and −2.45% for fixed. JIT
increased wall time by 5.93% to 7.59% across the four pairs. The fixed
reducer used 9.73% fewer allocated bytes than base. All four variants
exhausted the same budget. Total allocation does not measure retained
syntax or peak memory.

The 860-byte source produced a 52,264-byte plugin file. At 40M the
median preparation plus compiler time was 158 ms and the median loading
time was 271 ms. The median sum was 429 ms. This includes costs of the
external toolchain. Compared with the interpreted plan, JIT saved a
median 67 ms of warm CPU over 2,792,496 uses. Compared with fixed, it
cost an extra 14 ms of warm CPU. A cheaper compiler alone would still
need to beat the direct implementation. Four rounds on a shared host
do not predict other generators or larger workloads.

## Differential checks

In [separate runs](checks.csv) save fuel and depth, execute the candidate,
restore those counters, run the ordinary evaluator and return its answer.
Compare immediate identity or neutral heads, blockers and bounded spines,
remaining fuel and depth, including exhaustion. The ordinary evaluator
here uses cached mode. Both calls share the evaluator state. This tests
the observed reductions and cannot establish general equivalence. All
2,792,496 comparisons at 40M matched. A deliberately stale tree guard
returned all 243,057 calls to ordinary evaluation at 8M.

On 5338e92e the assignment starts 1,943 steps later. With limits of
8,001,943 and 40,001,943 the same 243,050 and 2,792,496 comparisons
matched at depth 71 in both runs. Both checks still
exhausted the budget.

## Replay

Use separate disposable checkouts at ebbd76da and absolute patch paths.
Run from the checkout root with the pinned switch at `_opam`. UPSTREAM
is the Cubical checkout above. The [profile patch](profile.patch)
reports rows by outer head in the order def, var, meta, other and outside,
each followed by its nested row. The site rows follow in ranks by calls,
exclusive steps and outer calls. Repeat the profile at 8M, 20M and 40M.

```sh
git apply "$PROFILE"
dune build --profile release agda-oxide/bin/agx.exe
FILE="$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
_build/default/agda-oxide/bin/agx.exe check --jobs 1 --eval-mode cached --max-steps 40000000 --include "$UPSTREAM" "$FILE"
```

In the second checkout apply the [trial patch](trial.patch). Keep the
executable at the checkout root so the loader finds the matching compiler
interfaces. Use the same FILE path. For the shorter controls substitute
`verify_plan`, `verify_fixed` and `miss` at 8M. Regenerate site identifiers,
fuel and expected counts when changing revisions.

```sh
git apply "$TRIAL_PATCH"
dune build --profile release agda-oxide/bin/agx.exe
cp _build/default/agda-oxide/bin/agx.exe ./bench.exe
ocaml -I +unix unix.cma .tools/run.ml ./bench.exe "$UPSTREAM" 4
TRIAL=verify ./bench.exe check --jobs 1 --eval-mode cached --max-steps 40000000 --include "$UPSTREAM" "$FILE"
```
