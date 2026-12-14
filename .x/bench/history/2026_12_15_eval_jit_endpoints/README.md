# Specialize the two endpoints of a Glue transport

On the 100M-step Woset Simulation prefix, the [new continuation](../../../../agda-oxide/jit/eval/README.md#specialize-both-endpoints)
saved 2.492G instructions (1.23%) and 778.5 MB of allocation (2.52%)
against [the previous opening plan](../2026_12_15_eval_jit_inputs/README.md).
With the new binary's hook disabled as the baseline, the complete
specialization saved 3.10% of instructions and 6.52% of allocation.
The installed checker has no hook. The root still exhausts its budget.

## Where the work went

The [work probe](work.patch) split every previous hit after the opening.
All 164,791 hits had the same shape. The centre was physically identical
to the result of transport on every occurrence. An observation like this
can suggest a rule. The rule itself has to account for a different base,
a blocker, the cost of discarded fields and all the calls on the way.

| Ordinary continuation | Ticks per hit | Specialization |
| --- | ---: | --- |
| Select the left pair | 1 | Read the guarded equivalence |
| Project the map and apply it | 4 | Charge two ticks for dispatch and projection, run the live application |
| Transport along the constant record line | 1 | Build a fresh neutral application |
| Select the right equivalence | 4 | Charge the analyzed cost |
| Project and apply its proof, then project the centre | 6 | Forward the transported value |

The [recognizer](../../../../agda-oxide/jit/eval/glue_centre.ml) can
follow a solved level argument, an equivalence built by a checked
definition, a copattern proof and the partial application that returns
the fibre. The result has the transported input in the first field of
the first field. No global names are part of recognition.

The [endpoint probe](count.patch) counted 164,791 record specializations.
Each right branch was certified for 10 ticks with an upper bound of
28 entries. The forward map used two ticks on this workload and can use
a different amount on another input. Of 5,460,483 hit ticks, 2,823,827
belonged to the previously skipped openings. The new path accounts for
2,307,074 further ticks directly and leaves 329,582 to the map. Every
tick still counts toward the limit. No result or output spine is cached.

## Whole-process measurements

[Raw process rows](totals.csv) use macOS arm64, OxCaml 5.4.0+ox, Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f`, native evaluation and one
worker. Each pair on w used six fresh processes in A, B, B, A, A, B
order. Take the median of each metric separately. Units are decimal.
Installation, guard checks, misses, fallbacks and the driver's counters
are included. The machine also ran other work.

| Comparison | Variant | Retired instructions, G | Allocated GB | Peak RSS MB |
| --- | --- | ---: | ---: | ---: |
| 1 | before | 202.300 | 30.924 | 1,110.36 |
| 1 | final | 199.808 | 30.146 | 1,108.90 |
| 2 | centre only | 200.302 | 30.223 | 1,105.97 |
| 2 | final | 199.803 | 30.146 | 1,108.49 |
| 3 | off | 206.245 | 32.249 | 1,116.88 |
| 3 | final | 199.847 | 30.146 | 1,107.39 |

All w processes stopped at origin 11459, 64,495 solved, 68,925 metas and
32 pending constraints (exit 3). All active variants had 233,799
candidates, 2,222 installations, 164,791 hits and 2,953 effect vetoes.
The centre alone saved 701.8 MB against the earlier plan. Adding the
left projection and direct record construction saved another 76.8 MB
and 0.25% of instructions in comparison 2. Its median RSS rose 0.23%
against the centre alone and fell 0.13% against the previous plan.
These small RSS changes are within the spread of the samples.

## Other roots and differential checks

Comparison 4 used one pair per root. h and p admitted the centre alone
on every hit. The resulting allocation savings were 5,730,144 bytes
each. The instruction differences on these five roots give no evidence
of a general speedup. Standard output agreed byte for byte on the three
completed checks. The exhausted pairs agreed at (1778, 58381, 62353, 1)
for g and (6459, 107647, 112444, 0) for p.

| Key | Path under Cubical | Status | Hits | Instructions vs before | Peak RSS vs before |
| --- | --- | --- | ---: | ---: | ---: |
| g | Algebra/Group/GroupPath | exhausted | 0 | +0.022% | −0.38% |
| h | HITs/SmashProduct/Hexagon | checked | 1,454 | +0.019% | −1.06% |
| p | HITs/SmashProduct/Pentagon | exhausted | 1,454 | −0.003% | +0.57% |
| b | Relation/Binary/Order/Woset | checked | 0 | +0.099% | −0.10% |
| s | Displayed/Subst | checked | 0 | +0.066% | +0.15% |

A separate `verify` run checked all 167,699 hits on w, h and p.
Reopening and running the ordinary transport from the saved incoming
state gave structurally equal values including blockers, equal fuel and
equal depth. The [native tests](../../../../agda-oxide/jit/eval/glue_centre_test.ml)
also check fresh spines, cold demand discovery, low fuel and depth,
changed solutions and rejection of unsafe discarded computations.

## Reproduction

Start each build from a disposable archive of `cfbd7982`. For the
new variants overlay `agda-oxide/jit/eval/` from `422f6488` only.
This keeps the project outside EvalJIT fixed across the concurrent
JavaScript backend update. Work outside the Git repository. Set
`BENCH` to this directory's absolute path, `UPSTREAM` to the pinned
Cubical checkout and put the pinned compiler and Dune on PATH.

Apply the [opening driver](../2026_12_15_eval_jit_glue/trial.patch)
and [depth observer](../2026_12_15_eval_jit_inputs/peak.patch) to
every variant. Use [centre_only.patch](centre_only.patch) on the new
version for the ablation. For example, in the final archive run

```sh
git apply "$BENCH/../2026_12_15_eval_jit_glue/trial.patch"
git apply "$BENCH/../2026_12_15_eval_jit_inputs/peak.patch"
dune build --root . --profile release -j 3 agda-oxide/bin/ag2o.exe
cp _build/default/agda-oxide/bin/ag2o.exe active.exe
TRIAL=peak /usr/bin/time -lp ./active.exe check --jobs 1 --eval-mode native \
  --diagnostics compact --max-steps 100000000 --include "$UPSTREAM" \
  "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

Use `TRIAL=peak` for before, centre and final, `TRIAL=off` for the
disabled control in the final binary and `TRIAL=verify` for the
differential run. The `stats` fields are mode, candidates, installations,
hits, effect vetoes, hit ticks, comparisons, credited opening ticks
and allocated bytes. The `end` fields are origin, solved, metas and
pending. To inspect individual hits, separately apply `work.patch`
to before or `count.patch` to final and rebuild. The former prints
the five charges above and whether the centre was identical to the
transport result. The latter prints the specialization, right ticks
and entry bound. Exclude these verbose runs from cost comparisons.
