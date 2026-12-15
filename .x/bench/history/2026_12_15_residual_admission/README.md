# Admit EvalJIT rules on remaining work

On the Woset Simulation prefix, [projected family fusion](../2026_12_15_projected_family/README.md)
still looked successful after Glue and transport were enabled. Most
of the calls it could have optimized had disappeared. The new
[admission rule](../../../../agda-oxide/jit/eval/README.md#price-the-work-left-by-earlier-versions)
makes different decisions for those two configurations.

## Count the population that pays for dispatch

In the [population trace](population.csv), inspect the 75 completed
reads that learned a family version. In the last one, the costly
comparison of `≺×→≡→isWeaklyExtensional`, the fraction of attempted
specializations that fused was 97.22% without earlier hooks and
92.31% with them. Consider the share of all remaining lambda
comparisons that could eliminate construction.

| Earlier hooks | Lambda comparisons | Attempted | Fused | Fused per comparison |
| --- | ---: | ---: | ---: | ---: |
| Off | 659,606 | 275,823 | 268,144 | 40.65% |
| Glue | 659,606 | 275,823 | 268,144 | 40.65% |
| Glue and transport | 522,124 | 75,247 | 69,462 | 13.30% |

Across the 75 reads, transport hit 935,172 times and charged 7,660,322
logical steps. These are neither dispatches nor savings for family
fusion. A lambda comparison inside a busy prefix observer that reaches
the family dispatch still incurs the filter. The population table counts
all lambda entries, including those before the delay. The metered runs
below start after the delay and include all inspections.

## Two decisions

Use the same integer prices for both decisions. Take one dispatch miss
as the unit, a saving of five on a fusion after its guard and an
allowance of 32 per trial for startup and observation. These are
policy inputs. To estimate their scale, fit the two previous changes
in retired instructions to `g × fused − c × lambdas` on the 75 reads.
The ratio `g / c` was about 6.5 on the previous release and 6.1 on
the pilot. Charging one per dispatch leaves about five per hit. The
fit conflates dispatch, allocation and collection costs. Two points
cannot establish a portable instruction cost. The startup allowance
uses the existing 32-entry training limit as a reserve. All three
prices need independent validation on other workloads.

**Local observation.** Start a new trial after the inspection delay
and restart when a prefix table first becomes active. Count only
direct completed fusions. A 1,024-entry window needs 177 hits because
`5h > (1024 − h) + 32`. Keep the rule after two winning windows.
Detach after a loss. In each configuration 24 short trials ended
without a decision. The [audit](audit.csv) verified the remaining
299,266 fusions with earlier hooks and 1,314,255 without them by
replaying the ordinary path. Replaying compares the same selected
state as the [previous audit](../2026_12_15_projected_family/README.md#coverage-and-differential-checks).
Every reported replay completed without discrepancy.

**Prior observation.** In a separate instrumented run leave the rule
attached to the end, restarting the shape profile at prefix activation.
The [history](history.csv) includes the suffix a local drop would hide.
Apply `Residual.forecast` once to the full counts, before attaching
any local trial in another run of the same configuration.

| Earlier hooks | Starts | Reached | Credited | Net units | Decision |
| --- | ---: | ---: | ---: | ---: | --- |
| Off | 99 | 4,932,706 | 1,356,354 | +3,202,250 | Try locally |
| Glue and transport | 174 | 3,212,150 | 466,337 | −419,696 | Withhold |

Net units are `6 × credited − reached − 32 × starts`. The second
row includes 75 restarts. The trial for this configuration then never
started. The first row allowed 99 trials, keeping 41 and dropping
34. A mismatched hook setting withheld the rule. Prior collection costs
an extra unrestricted instrumented run if no suitable recording is
available. The two recordings themselves cost 172,645,663,778 and
159,817,252,010 instructions respectively. Their costs are excluded
from the reuse comparisons below. This experiment reuses recordings explicitly. It does
not justify collecting them on every request.

## Check predictions on unseen dispatches

Use the last phase of each inspection. Group the first twelve
512-dispatch blocks into three windows of the selected width.
[Predictions](predictions.csv) compare the decision from windows
one and two with profitability on window three and on the full
suffix after the first two windows. Ignore the 24 incomplete samples
in both comparisons. These are model outcomes on held-out traffic,
not measured instruction savings.

| Width | Keep | Drop | Kept but lost in third | Dropped but won in third | Kept but lost over suffix | Dropped but won over suffix |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 512 | 10 | 65 | 0 | 31 | 0 | 30 |
| 1,024 | 35 | 40 | 0 | 6 | 0 | 5 |
| 2,048 | 41 | 34 | 0 | 0 | 1 | 0 |

All three rows have earlier hooks enabled. In the longest inspection,
the first two 1,024-entry windows had 168 and 190 hits. The third
had 194. The 2,048-entry rule kept this inspection but over the
full phase only 69,439 of 517,461 dispatches earned credit. Short
windows miss useful rules and longer windows can still miss changes
later in an inspection. The public library leaves prices and widths
to the driver.

## Compare the whole prefix

[Fresh process runs](runs.csv) on the fixed frontend all spent
91,971,589 logical steps through installation 68856. The private
cutoff deliberately interrupted checking at origin 11459 with 64,459
solutions, 68,888 metas and 32 pending entries. These are exit 3,
not successful checks. The following are medians of three runs per
configuration from the forecast series. The disabled rows retain
the same driver with family fusion switched off. Always uses the
original eight-observation rule without residual pricing. Local
uses two windows. Priced adds the prior screen.

| Earlier hooks | Family rule | Instructions | Allocated bytes | Peak RSS bytes |
| --- | --- | ---: | ---: | ---: |
| Off | Disabled | 173,817,117,943 | 28,608,083,416 | 467,484,672 |
| Off | Always | 172,616,479,052 | 28,130,653,832 | 477,904,896 |
| Off | Local | 172,683,302,544 | 28,145,479,616 | 463,781,888 |
| Off | Priced | 172,753,661,790 | 28,145,479,880 | 467,353,600 |
| Glue and transport | Disabled | 160,001,922,802 | 25,553,537,960 | 462,520,320 |
| Glue and transport | Always | 160,067,843,458 | 25,389,183,672 | 481,574,912 |
| Glue and transport | Local | 160,204,097,110 | 25,448,221,688 | 477,462,528 |
| Glue and transport | Priced | 160,070,002,959 | 25,553,538,184 | 464,863,232 |

Without earlier hooks the priced rule saved 0.61% of instructions
and 1.62% of allocation against disabled. Always was 0.08% cheaper
in instructions than priced. With earlier hooks, local increased
instructions by 0.13% against disabled. Priced withheld the rule.
Its instruction count was within 0.05% of disabled and within 0.01%
of always. Against always, the median peak fell 3.47% but allocation
rose 0.65%. The instruction and RSS samples vary. Withholding this
rule is a conservative decision for an instruction budget. Allocation
alone would favor a different policy.

In the initial series local changed instructions by −0.63% alone
and +0.07% with earlier hooks. A separate sweep suggested that
doubling width or pricing a saving at three units could improve
the latter. The interleaved follow-up against fresh disabled controls
showed +0.03% and +0.01% respectively. Neither change demonstrates
a repeatable gain. The driver remains experimental.

With earlier hooks enabled, Woset, Subst and Hexagon completed with
identical output under disabled, always and local. Local versus
disabled changed instructions by −0.07%, −0.21% and +0.29% in
these single runs. At the natural 100M budget on Simulation, always,
local and priced all exhausted at origin 11570 with 64,475 solutions,
68,889 metas and 33 pending entries. The prior used for the priced
limit covers only the training prefix. It predicts no tail behavior.

## Reproduction

Use the pinned OxCaml toolchain and Cubical checkout from the
[family experiment](../2026_12_15_projected_family/README.md#reproduction).
Follow it through `family.patch` on the fixed `fc4db09c` archive.
Use fresh one-worker native processes and the same 100M limit.
The driver and its environment variables live only in disposable
copies. Keep the stages separate.

1. Apply [population.patch](population.patch) to the family driver
   alone for the three shape surveys. Use `FAMILY=count` and
   `TRIAL=off`, `glue` or `peak`. The `case` fields follow
   population.csv after trial. The first field identifies an
   inspection by its entry fuel. The `filtered` column counts
   delayed entries of the outer syntax shape before the observer check.
2. Starting again from the family driver, take `agda-oxide/jit/eval/`
   from `c7cb10fa` and apply [residual.patch](residual.patch).
   This is the initial, sweep and followup driver.
3. For an unrestricted recording take the EvalJIT directory from
   `49fbd387` instead and add [holdout.patch](holdout.patch).
   Use `FAMILY=count RESIDUAL=off`. Join the `early` and `holdout`
   fields by entry fuel. An absent early phase contributes zeros.
   `hits_1` through `hits_12` count successive groups of 512
   dispatches in the final phase. Include a group in a prediction
   only if the reached count covers it. Sum both phases for the
   forecast and charge each nonempty phase once.
4. For the forecast series use the same `49fbd387` EvalJIT directory
   and [forecast.patch](forecast.patch) over residual.patch, omitting
   the holdout counters. Use the corresponding history only on priced
   rows. Rebuild the release executable for each stage.

```sh
dune build --root . --profile release -j 3 agda-oxide/bin/ag2o.exe
CUT=64459 TRIAL=peak FAMILY=on RESIDUAL=on WIDTH=1024 SAVING=5 SETUP=32 \
HISTORY=peak,174,3212150,466337 /usr/bin/time -lp \
  _build/default/agda-oxide/bin/ag2o.exe check --jobs 1 \
  --eval-mode native --diagnostics compact --max-steps 100000000 \
  --include "$UPSTREAM" "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

For `TRIAL=off` the corresponding history is
`off,99,4932706,1356354`. The driver checks the earlier hook
setting. The experimenter fixes the checkout, evaluator, workload
and definition of a dispatch. Use no history for the other policies.
Disabled has `FAMILY=off RESIDUAL=off`, always has
`FAMILY=on RESIDUAL=off`, and local has `FAMILY=on RESIDUAL=on`.
For counters replace `FAMILY=on` with `count` or `audit`.
The `gate4` fields in audit.csv run from width through partial,
followed by the eight `family` fields. The two unmetered counts
belong only to the original driver. On a drop, the settling call
can still reach the wrapper and run ordinary conversion.

The runs file lists process order within each series and earlier
configuration. The two forecast configurations ran concurrently.
Treat small changes with caution. Instructions and RSS are from
`/usr/bin/time -lp`. The last `stats` field counts allocated bytes.
Use `CUT=0` for the three [completed controls](../2026_12_15_eval_jit_warmup/README.md#fixed-budget-comparison)
and the natural Simulation limits. These rows leave the installation
and prefix fields blank.

## Integration checks

The dispatcher was also exercised without prior history on two later
frontends. Keep the archive and instrumentation above. Replace
`agda-oxide/semantics/elab/` and bring the production changes to
`unify.ml` from `6c245808` through each listed revision into the driver.
The spine delay patch uses extra parentheses around its final else
branch. Keep that branch intact when applying the solved projection
changes. Run the disabled control and the local audit with both
earlier hooks, plus a local audit without them.

| Frontend | Steps in all three runs | With earlier hooks | Without earlier hooks | Incomplete local trials |
| --- | ---: | ---: | ---: | ---: |
| `49fbd387` | 91,975,269 | 299,266 | 1,314,255 | 24 |
| `8bae0d81` | 91,841,029 | 299,266 | 1,314,255 | 18 |

The middle columns count fusions checked by ordinary replay.
The same installation, solver counts and pending length were reached.
Both revisions kept 35 and dropped 40 inspections with the earlier
hooks, keeping 41 and dropping 34 without them. The different work
budgets prevent direct attribution of these cross-revision changes
to the admission rule.
