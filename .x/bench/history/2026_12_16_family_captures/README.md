# Read projected captures without extending the environment

Measure the remaining construction inside the [bidirectional reader](../2026_12_16_projection_consumers/README.md).
The [decision](../../../decisions/2241_family_captures.md) separates
the ordinary unifier from EvalJIT. The driver installs experimental
hooks only in a disposable checkout. No RuntimeJIT code runs here.

## Work after earlier rules

Compare release builds on the same checker and Cubical input. Use the
median of three fresh invocations per row, including setup and training.
Only `SEG=on DROP=on` runs without `FLOW` contribute to these numbers.
All counts include the whole process. Allocation is cumulative and RSS
is a peak. The unit for both is bytes.

On `8a4c036e`, `prior` uses the previous reader and kernel. `core`
matches both application bodies together but still materializes both
closures. `direct` passes two unboxed views through the reader callback.
`bound` passes the live closure and the deferred inputs separately so
the kernel can specialize each argument order. Both reuse the checked
receiver on the deferred side only.

| Simulation limit | Build | Retired instructions | Allocated bytes | Peak RSS |
| --- | --- | ---: | ---: | ---: |
| 100M | prior | 167,401,241,930 | 25,101,116,608 | 489,816,064 |
| 100M | core | 167,230,560,329 | 25,101,116,608 | 489,816,064 |
| 100M | direct | 167,192,135,709 | 25,041,855,232 | 489,160,704 |
| 100M | bound | 167,169,453,959 | 25,041,855,232 | 487,833,600 |
| 600M | prior | 952,936,381,938 | 151,893,346,160 | 1,496,727,552 |
| 600M | core | 951,693,262,708 | 151,893,346,160 | 1,500,266,496 |
| 600M | direct | 951,377,046,981 | 151,421,718,032 | 1,510,883,328 |
| 600M | bound | 951,096,420,449 | 151,421,718,032 | 1,518,190,592 |

The shared match saved 0.1020% and 0.1305% of instructions. Relative
to `core`, `bound` saved another 0.0365% and 0.0627%. Against `prior`,
instructions fell by 0.1385% and 0.1931%, allocation by 0.2361% and
0.3105%. Peak RSS fell by 0.40% on the short prefix and rose by 1.43%
on the long one. The long run skipped 9,825,586 extensions and closures,
exactly 471,628,128 bytes at 48 bytes per hit. The 158,625 resumed
conversions still paid for construction.

Both limits exhausted the checking budget with status 3. Neither checked
Simulation to completion. All variants on this checker agreed on the
origin, solved count, meta count and pending work at `11570 64596 69010 33`
and `11452 64620 69010 0` respectively. The three controls completed
with status 0. Comparing `bound` with `prior`, allocated bytes were
unchanged and the audit created no family profiles.

| Completed control | Instructions | Peak RSS |
| --- | ---: | ---: |
| SmashProduct/Hexagon | −0.0438% | +0.30% |
| Sn/Multiplication | −0.0322% | −0.23% |
| Nat/Root | −0.1465% | −0.02% |

## Check the guard and replay

On the 600M prefix, 484 profiles saw 4,423,922 left and 5,401,664
right fusions. Rebuild the deferred closure for every guard in an
audit binary. Compare with the original relation code, including
133,701 left and 24,924 right rejections. All 9,984,211 verdicts
agreed. The measured builds omit this second guard.

Also replay the first selected pair and every 997th thereafter on a
snapshot without the segment and projection hooks. Open right then
left and use the incoming replay flag. All 10,019 sampled comparisons
agreed on fuel, depth, depth mark, both watches, lines, solved and
meta counts, pending work and replay. The sample covers 9,861 fused,
151 resumed and seven ordinary comparisons. The [Agda lemma](../../../../agda-oxide/semantics/core/unify/unify_spines.agda)
covers the capture offset given a valid saved receiver. Replay checks
the implementation on this input.

## Earlier designs

In the initial `440b745f` census all 9,824,859 accepted deferred bodies
used direct projections. The receiver was always at `k + 1` and the
trailing variable at an index from 2 through `k`. Only 8,056,915 live
bodies used the direct form. From the indices we estimate that looking up
the receiver again would traverse 162,249,777 original list cells and
looking up the trailing variable would traverse 125,112,848.
All 158,625 rejections had at least one index over 32.

The table reports instruction changes against `base` on that checker.
The short column uses three runs per build and the long column uses
one. Saving more list walks did not by itself reduce the whole cost.

| Design | 100M | 600M |
| --- | ---: | ---: |
| `view` supplies a separate point, no receiver reuse | +0.0947% | −0.0170% |
| `slots` splits the walk and passes a capture callback | +0.2740% | +0.2213% |
| `fixed` passes two eagerly read positions and values | +0.2757% | +0.2047% |
| `common` keeps the old reader and factors out a higher-order match | +0.2161% | +0.2701% |

The first three saved 48 bytes per hit but increased long-prefix peak
RSS by 4.32–4.35%. `common` left allocated bytes unchanged. Keep these
exploratory builds separate from the later checker comparisons.

## Repeat after the termination update

Repeat the 600M comparison at `0910d75b` with the committed reader.
The median of three runs per build moved from 952,400,339,330 to
950,648,748,731 instructions (−0.1839%) and from 151,893,243,400 to
151,421,615,256 allocated bytes (−0.3105%). The allocation delta
differs from 48 bytes per hit by 16 bytes over the entire run.
Peak RSS moved from 1,774,780,416 to 1,722,679,296 bytes (−2.94%).
The RSS change reversed sign across checker versions. Do not assume
a smaller live set. Stop fields, verdicts and replay counts agreed
with the preceding audit.

## Reproduce

Use `new_pair` from the [previous recipe](../2026_12_16_projection_consumers/README.md#reproduce)
as `base` with OxCaml 5.4.0+ox on macOS arm64, one worker and Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f`. Keep the checkout outside
the disposable tree `$TREE`. Start each variant from a fresh copy of
its specified parent. Apply linked patches inside the tree with
`git apply --no-index -p1`.

* Apply [meter.patch](meter.patch), [view.patch](view.patch) or
  [common.patch](common.patch) to `base` for the corresponding variant.
  Apply [slots.patch](slots.patch) to `view` and [fixed.patch](fixed.patch)
  to `slots`.
* For `prior`, update `base` from the checkout root.

```sh
git diff 440b745f 8a4c036e -- agda-oxide/semantics |
  (cd "$TREE" && git apply --no-index -p1)
```

To prepare the shared source, update `prior` from the checkout root.

```sh
SP=agda-oxide/semantics/core/unify/unify_spines.ml
git diff 8a4c036e 635ed1af -- "$SP" |
  (cd "$TREE" && git apply --no-index -p1)
```

For `core` apply [core.patch](core.patch) to that source to remove the
unused entry. For `head` use another copy of the shared source with
the committed reader and the matching private call site.

```sh
LIB=agda-oxide/jit/eval
for file in projected_family.ml projected_family.mli
do
  git show "635ed1af:$LIB/$file" > "$TREE/$LIB/$file"
done
sed -i '' 's/~relation:same_projected_relation ~compare/~relation:same_projected_relation_under ~compare/' "$TREE/$SP"
```

For `bound` apply [measured.patch](measured.patch) to `head` to
restore comments and formatting from the measured source. For `direct`
and `audit` apply [direct.patch](direct.patch) and [audit.patch](audit.patch)
respectively to separate copies of `bound`. For `trunk_prior`, `trunk`
and `trunk_audit` update `prior`, `head` and `audit` respectively.

```sh
git diff 8a4c036e 0910d75b -- agda-oxide/semantics |
  (cd "$TREE" && git apply --no-index -p1)
```

Use the [release build and run commands](../2026_12_16_projection_tails/README.md#reproduce)
with `TRIGGER=path`, the root under `Cubical/`, limit, `SEG`, `DROP`
and `FLOW` in [runs.csv](runs.csv). Leave empty settings unset.
For `SEG=census` use `LEFT=count BOUNDS=count`. Read allocated bytes
from the last `stats` field and instructions and maximum RSS from
`/usr/bin/time -lp`. Compare stdout, exit status, non-allocation
statistics and stop fields for each checker, root and limit.

* [events.csv](events.csv) uses `links` offsets 0–8, `bodies` 0–1,
  `fields` 6 and `route` 0. Field hits include body hits. The routing
  counter records entry to Glue dispatch before candidate selection.
* [checks.csv](checks.csv) uses the audit's four `kinds` counters
  and `links` offsets 19–24. The audit aborts on any discrepancy.
* [captures.csv](captures.csv) uses four blocks of 16 `kinds` counters
  in `meter`, right then left for hits, then right and left for misses.
  Prefix columns sum offsets in the original list for ordered deferred
  captures in range. The limit column includes either side.
