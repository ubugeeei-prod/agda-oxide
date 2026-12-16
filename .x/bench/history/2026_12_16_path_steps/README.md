# Reuse completed calls while opening a dependent path

[Decision](../../../decisions/2271_path_steps.md) ·
[Processes](runs.csv) · [Earlier and current rules](events.csv) ·
[Path steps](paths.csv) · [Repeated bodies](calls.csv)

## Whole checker

Run the private TrustedEval driver after the existing Glue, bound,
field-input and projected-family rules. The base already uses their
specializations. Each process pays for setup, sampling, lookup,
fallback and cleanup. Use `SEG=on DROP=on` with `FLOW` unset.
The first four rows are medians of three fresh processes per build
and budget. The last two are a single pair after the solution-scope
update. Allocation is cumulative. RSS is a peak.

| Checker | Simulation | Driver | Retired instructions | Allocated bytes | Peak RSS bytes |
| --- | --- | --- | ---: | ---: | ---: |
| `3e5ba5e8` | 100M | base | 168,374,413,532 | 24,965,967,920 | 476,348,416 |
| | 100M | candidate | 166,184,127,519 | 24,436,139,616 | 489,668,608 |
| | 600M | base | 956,633,920,650 | 150,843,619,816 | 1,773,240,320 |
| | 600M | candidate | 944,173,114,389 | 146,654,074,136 | 1,638,137,856 |
| `cb1f98fd` | 600M | new_base | 957,799,907,339 | 150,843,619,824 | 1,770,717,184 |
| | 600M | new_candidate | 945,036,082,511 | 146,654,074,144 | 1,585,758,208 |

Instructions fell by 1.3008% and 1.3026% at 100M and 600M.
Allocation fell by 2.1222% and 2.7774%. RSS rose by 2.80% at
100M and fell by 7.62% at 600M. The single updated pair used
1.3326% fewer instructions and 2.7774% less allocation. Its peak
fell by 10.45%. RSS is sensitive to the checker build and budget.

All Simulation runs exhausted the step budget with status 3.
Origin, solved count, meta count and pending work matched at
`11570 64596 69010 33` and `11452 64620 69010 0`. These are
prefixes. Neither budget completed the module.

Three controls completed with matching stdout and status 0.
No path-call window opened in the separate counter runs.
Each delta compares medians of three processes on `3e5ba5e8`.

| Control | Instructions | Allocated bytes | Peak RSS |
| --- | ---: | ---: | ---: |
| SmashProduct/Hexagon | +0.0068% | +176 | −0.2349% |
| Sn/Multiplication | +0.0560% | +208 | +0.0522% |
| Nat/Root | +0.1081% | +176 | +0.0082% |

## Correct the attribution

The [previous regions](../2026_12_16_relation_residual/README.md)
could restart on the same physical syntax during nested evaluation.
Checking just the active flag also allowed a restart during application
of the path body. Disarm the syntax marker at its first match.
At each expensive opening, require that its expression fuel delta
equals the completed nested regions plus the other tick sites.
Subtract nested regions from enclosing regions exactly once.

| Exclusive work, 600M | Steps |
| --- | ---: |
| Transport | 17,098,526 |
| Live bound | 5,264,539 |
| Projection | 3,294,478 |
| Case-tree body outside those regions | 10,466,048 |
| Copattern selection outside those regions | 4,041,948 |
| Other field operations | 1,657,380 |
| Total for the expression | 41,822,919 |

The previous unclassified remainder of 23,729,936 was too high.
The seven tick sites now cover all 16,165,376 steps outside the
regions. The outer eliminator and path-body application still cost
52,330 and 7,867,506 steps respectively, outside the table.
Among the expensive openings, 4,799 projected and 3,399 other
applications had a non-idle observer. Leave those alone.

## Find repeated work

For each expression, log at most 1,024 completed case-tree bodies.
Before entering a body, look for an earlier completion with the same
callee, physical body, pairwise identical operand values and pairwise
identical surplus arguments. Count descendants separately but sum
only outermost repeats to estimate coverage. The diagnostic scan is
linear in retained entries per query. The candidate uses one direct
slot and compares at most 32 inputs.

Of 14,112,946 entries at 600M, 6,960,888 repeated a completed call.
The 3,431,938 outermost repeats covered 12,484,114 ticks. Those
costing at least three covered 9,289,102. Callees 4450 and 4620
accounted for 3,139,800 and 2,372,058 of the latter. These identifiers
are specific to this run. The rule learns from actual hits and has
no built-in callee list. The scan checks for calls to `taint`.
It cannot establish replay safety.

## Keep the earlier observations

Apply the experiment around the entire right opening, including path
application. The expression census above has a narrower boundary.
Use the current projection consumer and exclude competing observers
before activating a window. No result survives the opening.

| 600M diagnostic | Windows | Hits | Replayed ticks | Earlier Glue hits | Earlier Glue ticks |
| --- | ---: | ---: | ---: | ---: | ---: |
| base | 0 | 0 | 0 | 1,087,886 | 37,137,840 |
| pilot | 44,132 | 1,430,695 | 13,104,105 | 778,962 | 26,546,160 |
| learn | 44,132 | 806,561 | 9,558,157 | 1,084,792 | 37,031,760 |
| candidate | 44,132 | 797,700 | 9,505,252 | 1,087,886 | 37,137,840 |

The pilot occupied the Glue observer on every capture. Its apparently
larger coverage displaced 10,591,680 earlier ticks. Sampling once per
128 openings in each inspection cut that interference to 106,080
ticks. Compared with the first 100M baseline process, the two trials
reduced instructions by 0.2931% and 1.0240% and increased peak RSS
by 0.99% and 2.36%. The 600M pilot and learning runs had counters
enabled. Use them for coverage only.

The [candidate](candidate.patch) uses a separate counter at the
existing prefix invalidation boundary. Any change or saturation
vetoes the observation, including its parents. Take the absolute peak
on a miss and propagate the translated peak on a hit. The earlier
Glue counts now agree with the base. A reused parent also bypasses
397,188 field dispatch hits. Count those savings once. The replayed
ticks are still charged against the logical budget.

The [audit](audit.patch) reruns the ordinary body for every hit with
path reuse disabled. Restore the pre-hit fuel and block bound first.
Check the value, fuel, depth, exact peak, depth mark, block bound,
solutions, metas, pending work, demand, observer flags, effect stamp
and record-line count. All 100,829 short-prefix and 797,700 long-prefix
hits agreed on `3e5ba5e8`. The updated 600M audit also agreed on all
797,700. Replaying the bodies restored the full field hit count.
These checks use [the library](../../../../agda-oxide/jit/eval/path_calls.ml)
through a private driver. Default evaluation and RuntimeJIT are unchanged.

## Reproduce

Use macOS arm64, OxCaml 5.4.0+ox, one worker and Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f`. Start from `new_candidate`
of the [paired reader](../2026_12_16_relation_residual/README.md#reproduce)
in a disposable `$TREE`. Set `$HERE` to this directory in the checkout.
Apply patches inside the tree with `git apply --no-index -p1`.
From the checkout root, build the sources for `base`.

```sh
git diff 3c75be93 3e5ba5e8 -- agda-oxide/semantics |
  (cd "$TREE" && git apply --no-index -p1)
```

* For `counts` and `calls` take separate copies of `base`. Apply
  [trace](../2026_12_16_relation_residual/trace.patch) then
  [regions](../2026_12_16_relation_residual/regions.patch) to both.
  Apply [sites.patch](sites.patch) to the first and
  [calls.patch](calls.patch) to the second.
* Apply [pilot.patch](pilot.patch) to `base` for `pilot` and add
  [learn.patch](learn.patch) to that for `learn`.
* For `new_base` update `base` as follows. The [merge](merge.patch)
  preserves the private observer on solved spines and scope cleanup.

```sh
E=agda-oxide/semantics/core/eval
git diff 3e5ba5e8 cb1f98fd -- agda-oxide/semantics \
  ":!$E/eval_application.ml" ":!$E/eval_limits.ml" |
  (cd "$TREE" && git apply --no-index -p1)
for file in eval_application.ml eval_limits.ml
do
  git show "cb1f98fd:$E/$file" > "$TREE/$E/$file"
done
(cd "$TREE" && git apply --no-index -p1 "$HERE/merge.patch")
```

For `candidate` or `new_candidate` start from `base` or `new_base`
respectively. For `audit` or `new_audit` also apply [audit.patch](audit.patch)
to the matching candidate.

```sh
LIB=agda-oxide/jit/eval
for file in eval_jit.ml eval_jit.mli path_calls.ml path_calls.mli
do
  git show "1e8678a2:$LIB/$file" > "$TREE/$LIB/$file"
done
(cd "$TREE" && git apply --no-index -p1 "$HERE/candidate.patch")
```

Use the [release build and run commands](../2026_12_16_projection_tails/README.md#reproduce)
with `TRIGGER=path` and root, limit, `SEG`, `DROP` and `FLOW` from
[runs.csv](runs.csv). Leave blanks unset. For `SEG=census` set
`LEFT=count BOUNDS=count`. Take instructions and peak RSS from
`/usr/bin/time -lp` and allocated bytes from the final `stats` field.
Compare stdout, status and stop fields within each root and limit.

* [paths.csv](paths.csv) reads `stages` rows 1 and 5 of width 32.
  Take offsets 0, 6, 18–21, then `bill` sites 0–6 for the corresponding
  arm, then offsets 26–30. Check each row's step sum.
* [calls.csv](calls.csv) reads `leaf`, the identifier and twelve counts,
  ordered by outer clean steps. Costs are inclusive until the outer
  filter removes nested repeats.
* [events.csv](events.csv) uses `stats` 0–4 after the mode, `fields` 6,
  `bodies` 1, `links` 3 and 7 and `reuses` 0–5. For the two pilot designs
  use only 0–3 of `reuses`. Offers count visits before callee selection
  in the candidate and after selection in `learn`.
