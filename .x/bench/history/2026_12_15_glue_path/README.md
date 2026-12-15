# Apply a partial path and read back a projected Glue face

On the Woset Simulation prefix, reusing the quoted lambda body of a
selected face saved **424,848,328 allocated bytes** and about **1.10% of
process instructions**. Applying a partial path directly saved another
3,619,824 bytes. Its instruction benefit was inconclusive. The two
[EvalJIT operations](../../../../agda-oxide/jit/eval/README.md#apply-a-partial-path-to-the-current-point)
remain independent options in a private checker. The installed checker
and RuntimeJIT are unchanged.

## Follow the work past the path

Start with [both openings](../2026_12_15_glue_dispatch/README.md). In the
split kernel the driver tries a plan inside the lambda cache miss, after
the projected relation check. Preserve warmup, the active earlier rules
and the local residual trial. One visit still reserves one ticket. Only a
left hit that returns from comparison earns credit. The 27,866 visits in
62 inspections produced 1,047 opening plans, one keep and no drop.

The [phase run](phases.csv) used ordinary path application and specialized
readback. Group by the cost of the left opening before conversion. Count
through forcing the partially applied function, applying it at the point,
running the consumer, then returning from conversion of the two opened
values. Each figure is charged work. Conversion includes the calls that it
makes, so do not add any readback counters to these totals.

| Left cost | Hits | Through force | Application | Consumer | Conversion |
| --- | ---: | ---: | ---: | ---: | ---: |
| Below 128 | 18,872 | 452,928 | 113,232 | 0 | 3,565,900 |
| At least 128 | 1,766 | 1,395,216 | 250,276 | 0 | 333,278 |

Of the 2,211,652 left steps, only 363,508 occur in path application.
The expensive group spends 84.8% of its opening on obtaining the function.
The cheap group spends 86.3% of opening plus conversion in conversion.
A consumer costing zero steps can still allocate.

### Two application targets

In a preliminary build on `d01540bf` one target per opening handled
18,364 identities and no projections. Two targets per opening handled
18,364 and 1,348. Sharing two targets across opening replacements inside
one inspection handled 18,841 and 1,735, respectively. The split kernel
reproduced those last counts. Retain function and tree witnesses, check
the live consumer and copy at most 32 ready arguments. For projection
run both operands in collector order and skip the temporary constructor.
Keep bound searches, effects and stuck continuations live.

### Four readback slots

After the prefix succeeds, the kernel chooses a branch. Each left hit
reached four projected readbacks. The selected closure captures the
current point and four other inputs. Retain the small quoted lambda
body under the guards in [Glue_readback](../../../../agda-oxide/jit/eval/glue_readback.mli).
An endpoint and a field select one slot. Four weak identity checks
avoid retaining the operand graph through the key. A match must also
pass the code, state, level, projection, depth and fuel checks.

Use the prefix observer only around ordinary quotation. Veto a tainted
sample, including entry into an earlier Glue rule. Reserve 256 levels
above observed depth for bounded walks that do not enter the depth
counter. Charge the original quotation and instantiate its body under
the present endpoint environment. Conversion, including any obligation
to replay with solving enabled, remains in the kernel.

Of 82,552 calls, 10,332 observed ordinary quotation and 72,220 reused
a body (87.48%). The latter charged 902,750 steps through application.
Only 884,695 of these were quotation steps replaced by a charge. They
represent 22.69% of the 3,899,178 conversion steps. The remaining
18,055 application steps ran on current inputs. No fuel discount was
given.

## Measure the whole process

[Runs](runs.csv) are in execution order within each binary. Each row
below reports the medians of three processes, including imports,
building the versions, misses and collection. Both existing openings, Glue transport
and transport prefix reuse were active. Compare percentages within the
same binary and keep counter and replay runs separate.

| Binary and options | Retired instructions | Change | Allocated bytes | Peak RSS bytes |
| --- | ---: | ---: | ---: | ---: |
| matched, neither | 164,663,005,888 | — | 25,201,142,512 | 467,550,208 |
| matched, path only | 164,638,121,678 | −0.015% | 25,197,522,688 | 461,930,496 |
| matched, readback only | 162,854,717,092 | −1.098% | 24,776,294,184 | 469,024,768 |
| matched, both | 162,945,983,111 | −1.043% | 24,772,674,360 | 468,893,696 |
| resume, neither | 164,771,253,685 | — | 25,201,142,512 | 466,321,408 |
| resume, readback only | 162,954,195,270 | −1.103% | 24,776,294,184 | 466,452,480 |

The first four rows vary only the two options. The instruction ranges
of path only and neither overlap. Adding path application to readback
increased the median by 91,266,019 instructions. In the earlier
`d01540bf` build, the same four settings gave +0.036% for path only,
−1.170% for readback and −1.131% for both against 163,366,693,139.
Allocation differences agreed exactly. Prefer readback for the next
trial. No change to history collection or the admission constants.

The `matched` driver can check for a projected branch twice on a
miss. The [follow-up](resume.patch) resumes inside face substitution
after the first check. This matters if an operand can be suspended.
It also restores the depth marker for the caller on exceptional exits.
Use `resume` for further work. Its last pair overlapped other builds
on the shared host. The medians do not establish a wall-time change.

## Differential tests and controls

In [separate audits](observations.csv), replay each hit from a
pre-operation snapshot. Compare structural values, fuel, depth, line
count, solved and meta counts, and the identity of the pending list.
Both drivers matched ordinary evaluation on every audited hit.

| Earlier rules | Right openings | Left openings | Reused quotations |
| --- | ---: | ---: | ---: |
| Active | 26,139 | 20,638 | 72,220 |
| Off | 27,770 | 21,894 | 76,516 |

Every fixed run installed meta 68,856 at origin 11,459 with 64,459
solutions, 68,888 metas, 32 pending and 8,155,650 steps left. The
driver deliberately exhausts the rest of the 100,000,000 budget here
(exit 3). The work to this point was 91,844,350 steps in all variants.
These are TrustedEval differential tests. The [safe model](../../../../agda-oxide/jit/eval/glue_readback.agda)
assumes a valid observation. It does not verify the observer or the
OxCaml implementation.

With the cutoff disabled, the [controls](controls.csv) for Woset,
Displayed/Subst and HITs/SmashProduct/Hexagon all returned 0 with
byte-identical standard output and zero opening visits. Allocation
matched with neither or both options. Instructions changed by −0.009%,
+0.001% and −0.027%, respectively. Each pair ran once.

The same `matched` binary produced these single comparisons against
neither option on uncut Simulation. Standard output, resource
diagnostics and exit state agreed within each budget.

| Steps | Options | Instructions | Fewer allocated bytes | Peak RSS |
| --- | --- | ---: | ---: | ---: |
| 100M | Readback | −1.046% | 454,850,160 | +0.095% |
| 100M | Both | −1.056% | 458,729,680 | +0.454% |
| 300M | Readback | −1.130% | 1,288,983,672 | +0.201% |
| 300M | Both | −1.165% | 1,299,949,960 | +1.108% |
| 600M | Readback | −0.936% | 2,416,163,672 | −4.135% |
| 600M | Both | −0.860% | 2,436,653,768 | +1.475% |

At 100 million steps the checker stopped at origin 11,570 with
64,475 solutions, 68,889 metas and 33 pending. At 300 and 600 million
it stopped at origin 11,452 with 64,499 solutions, 68,889 metas and
zero pending. **Every Simulation attempt exited 3.** An empty pending
list here does not establish success. No stopped run publishes a
successful check or reusable history.

In the longest attempt the combined version increased peak RSS by
25,870,336 bytes. On `d01540bf` the corresponding increase was
34,226,176 bytes. The readback-only RSS change varied in sign across
budgets. Some control runs overlapped other work. The allocation
saving alone is insufficient evidence for a peak memory improvement.

## Reproduction

Use pinned OxCaml 5.4.0+ox, a single worker on macOS arm64 and
Cubical `f92da774dd687f717fd0db4e095768e1b73c7a8f` as `UPSTREAM`.
The measurement base is `5897a64a` with just the two EvalJIT changes.
Subsequent qualifier cleanups were integrated separately. Build the
private executable in a fresh disposable tree for each binary. The
three-commit range below starts before the two implementation commits
and ends at the report. Include only the files used by the driver.

```sh
dir=.x/bench/history/2026_12_15_glue_path
patches="$PWD/$dir"
report=$(git log -1 --diff-filter=A --format=%H -- "$dir/README.md")
work=$(mktemp -d)
git archive 5897a64a | tar -xf - -C "$work"
jit=agda-oxide/jit/eval
git diff -U1 "$report~3" "$report" -- "$jit/dune" "$jit/eval_jit.ml" \
  "$jit/eval_jit.mli" "$jit/glue_opening.ml" "$jit/glue_opening.mli" \
  "$jit/glue_readback.ml" "$jit/glue_readback.mli" \
  "$jit/glue_readback_test.ml" "$jit/glue_readback.agda" |
  (cd "$work" && git apply --no-index)
cd "$work"
git apply --no-index "$patches/driver.patch"
git apply --no-index "$patches/comparison.patch"
git apply --no-index "$patches/path_count.patch"
```

The [driver](driver.patch) adds the earlier rules, observations and
process counters. [Comparison](comparison.patch) installs the trial
and [path counters](path_count.patch) report direct applications.
This is `matched`. For `resume` also apply [resume.patch](resume.patch).
For `mphase` instead apply [phases.patch](phases.patch) to `matched`.
The phase variant also restores the marker on exceptional exits.
Build just the checker and set the flags from the CSV row. For example,
the following runs `read1` on the fixed prefix.

```sh
dune build --root . --profile release -j 4 agda-oxide/bin/ag2o.exe
TRIAL=peak LOCAL=1 WIDTH=1024 SAVING=5 SETUP=32 WIDE=0 PAIR=1 \
  CUT=64459 LEFT=on READBACK=on PATHS=off \
  /usr/bin/time -lp _build/default/agda-oxide/bin/ag2o.exe check \
  --jobs 1 --eval-mode native --diagnostics compact --max-steps 100000000 \
  --include "$UPSTREAM" \
  "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

Use `CUT=0` and the indicated step limit for uncut controls. For Woset
drop `/Simulation`. The other roots under `Cubical` are
`Displayed/Subst.agda` and `HITs/SmashProduct/Hexagon.agda`.
Use `TRIAL=off` to omit earlier transport rules. `LEFT=count` reports
observations and `LEFT=audit` also replays hits. The last `stats`
field is allocated bytes. Retired instructions and maximum RSS come
from `time`. Some runs overlapped other work. Treat the numbers as
local measurements of these inputs.
