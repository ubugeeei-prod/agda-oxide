# Fuse projected family openings with conversion

The last [inspection in the Woset interval](../2026_12_15_conversion_retries/README.md)
compares applications of `≺×→≡→isWeaklyExtensional`. After
[spine sampling and bounded retention](../2026_12_15_inspection_costs/README.md)
it still spends 9,370,839 steps. This experiment removes an intermediate
datatype spine on the way to a one-step conversion. It preserves the step.

## Find a repeated sequence

The [shape survey](shapes.csv) records 659,611 completed pairs of
openings in inspection 32. In three frequent classes, two definitions
meet after opening a general application on the right. A left captured
variable accounted for 69,646 such pairs, an applied variable for
17,867 and another general application for 210,731. Step totals are
inclusive of nested comparisons and must not be added.

A bounded syntax sample shows e.g. `Σ v10 v10 (v9.0) (λ x → …)`
and variants at different offsets. The two parameters often read
rigid level 1 and the projection reads rigid level 2. This suggests
specializing the right opening, leaving the left to the evaluator.
Neither the spelling, global number, levels nor Woset itself are
built into [the version](../../../../agda-oxide/jit/eval/projected_family.ml).
Only the private counter uses a fixed interval.

## Coverage and differential checks

Count normally returning calls that passed the driver's initial filter.
One profile belongs to an inspection. The ready count is taken at
successful return from the outer spine check. The final two columns
refer to inspection 32 only.

| Earlier hooks | Profiles | Ready | Calls | Fused | Resumed | Last calls | Last fused |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Off | 92 | 75 | 1,398,404 | 1,356,354 | 8 | 275,823 | 268,144 |
| Glue and transport | 92 | 75 | 505,558 | 466,935 | 0 | 75,247 | 69,462 |

The other calls take the ordinary path. With the two earlier hooks
enabled many of these openings are already bypassed. The numbers
are conditional on reaching the hook, not fractions of all conversions.

In [audit runs](audit.csv), every fused call also ran the ordinary
two openings and conversion with the entry fuel restored. The driver
checked normal completion, remaining fuel, depth, solution count,
meta count, pending queue identity, replay flag, admission threshold
and capture delay. No discrepancy was detected. This checks selected
observations and does not compare the entire heap. In a separate
full audit of all three hooks, the earlier drivers also checked
150,181 Glue openings and 935,172 transport prefixes.

## Work to the same installation

The [measurements](runs.csv) use the median of three release runs per
configuration. All five configurations spend **91,971,589** steps to
install meta 68856, with 64,459 solutions, 68,888 metas and 32 pending
entries at origin 11459. These are intentional interruptions (exit 3).
The first column controls both Glue and the transport prefix.

| Earlier hooks | Family | Instructions | Allocated bytes | Peak RSS bytes |
| --- | --- | ---: | ---: | ---: |
| Off | Off | 173,690,138,553 | 28,608,082,856 | 465,682,432 |
| Off | On | 172,543,111,982 | 28,130,653,272 | 480,362,496 |
| On | Absent | 160,019,555,041 | 25,553,537,208 | 464,519,168 |
| On | Off | 160,008,183,927 | 25,553,537,400 | 464,896,000 |
| On | On | 160,073,912,979 | 25,389,183,112 | 484,524,032 |

With earlier hooks off, fusion saved 0.66% of instructions and
477,429,584 bytes (1.67%). With both earlier hooks on, fusion saved
164,354,288 bytes (0.64%). Instructions rose 0.04% against the
disabled driver and 0.03% against the original driver without the
call site. The instruction ranges overlap in the combined runs.
These comparisons include creating profiles and dispatching misses.

Peak RSS rose 3.15% in isolation and 4.22% in combination in these
samples. A smaller allocation total gives no peak memory guarantee.
A preliminary build also saved allocation but showed −0.51% and
+0.07% instructions respectively. Its RSS changes had mixed signs.
The pilot used the same release flags with a `[@zero_alloc]` assertion
on `inputs`. The development build could not establish that assertion
through the evaluator boundary, so the final implementation omits it.
The main table uses fresh runs of the final source.

The evidence supports keeping the version available to experiments.
It does not support enabling this hook unconditionally when transport
prefixes are already specialized.

## Other inputs and exhaustion

With the earlier hooks enabled, fresh runs with fusion off and on
completed Woset, Displayed/Subst and SmashProduct/Hexagon with
byte-identical output and unchanged allocated bytes. Instructions
changed by +0.16%, −0.02% and −0.01% respectively. These are single
pairs. At the natural 100M limit, Simulation still exhausted at
origin 11570 with 64,475 solutions, 68,889 metas and 33 pending
entries, both with fusion alone and with all three hooks enabled.
No run established success for Simulation.

## Reproduction

Use the pinned toolchain and Cubical checkout from the
[inspection experiment](../2026_12_15_inspection_costs/README.md#reproduction).
Use a disposable archive of `fc4db09c` and follow the instructions
through `sampling.patch` and `retention.patch`, keeping the private
driver and frontend fixed. This is the control with no family hook.
For the new driver, take `agda-oxide/jit/eval/` from `69757838`,
apply [family.patch](family.patch) at the archive root and rebuild.
The hooks and environment variables belong only to this private
executable. It depends on EvalJIT and uses TrustedEval.

```sh
dune build --root . --profile release -j 3 agda-oxide/bin/ag2o.exe
CUT=64459 TRIAL=peak FAMILY=on /usr/bin/time -lp \
  _build/default/agda-oxide/bin/ag2o.exe check --jobs 1 \
  --eval-mode native --diagnostics compact --max-steps 100000000 \
  --include "$UPSTREAM" "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

- Set `TRIAL=off` to disable the two earlier specializations and
  `TRIAL=peak` to enable them. Select `FAMILY=off` or `on` for each
  measured row. Use fresh processes. The driver reports allocation
  as the last field of `stats`. Time reports retired instructions and
  maximum resident bytes. Blank steps and meta indicate no cutoff.
- Use `FAMILY=count` for counters, `FAMILY=audit` for the replay
  checks and `TRIAL=verify FAMILY=audit` to audit all three hooks.
  The eight fields after `family` follow audit.csv after the settings.
  Exclude audits from performance comparisons.
- For shapes, start from the sampling build alone. Apply
  [survey.patch](../2026_12_15_inspection_costs/survey.patch) and
  [openings.patch](../2026_12_15_inspection_costs/openings.patch)
  with `PROFILE=3 WAYS=4 LIFE=64 TRIAL=off`. The `shape` fields
  follow shapes.csv. The patch defines the syntax and value codes.
  Samples keep one representative per hash bucket. Hashes never
  discharge a conversion.
- Use `CUT=0` for the [three controls](../2026_12_15_eval_jit_warmup/README.md#fixed-budget-comparison)
  and the natural Simulation limits (`limit` and `lpeak`). The
  interrupted rows use `CUT=64459`. Within each release pair of
  configurations, alternate the order as off/on, on/off, off/on.
  Each of the combined pairs follows one absent-driver control.
  The two groups of pairs ran concurrently. These comparisons focus
  on work and include the observed variation in process memory.
