# Reuse Glue openings across changes to the environment

On the Woset Simulation prefix, [selective guards](../../../../agda-oxide/jit/eval/README.md#which-inputs-can-change)
skipped 36,247 additional line constructions. The previous private
EvalJIT saved most of the available work. The new version reduced
whole-process instructions a further 0.25% and cumulative allocation
0.64%. Within the new binary, enabling the specialization saved 1.97%
of instructions and 4.11% of allocation. The installed checker still
has no driver for this experiment.

## Find the missing evidence

The [previous experiment](../2026_12_15_eval_jit_glue/README.md) required
every captured operand to match. An exploratory survey of its 14,610
installations on 100M steps compared each body to the two resident plans.
There were 74 initial observations or unmatched bodies, 10,322 deeper
entries with matching cells, 4,210 with changed cells but unchanged branch
inputs, and four with changed branch inputs. Half the 4,210 had twelve
slots, half sixteen. Even the syntactic free variables could differ.

On the twelve-slot family, applying an identity to the path eliminator
at the fresh point returned Glue. The path was computed from projections
of a copattern. Its receiver could be a fresh blocked value over the
same argument. The branch environment used slots 1, 3, 4 and 8 (zero
based). The sixteen-slot variant also had a receiver with several
varying arguments. We kept its ordinary identity check.

After handling the simple projection, the 35M sample exposed 6,103
openings with eight slots. In 6,084, the direct path had a new wrapper
but the same function and four argument cells as the previous occurrence.
The first branch input was accessible through the last application of
the path and had no separate environment slot. This motivated checking
the whole application spine and copying the current cells into the
continuation in their existing order.

| Pilot on 60,459 candidates at 35M | Installs | Hits |
| --- | ---: | ---: |
| Previous | 3,822 | 32,796 |
| Peak depth and computed path guards | 589 | 36,029 |
| Add direct paths to the same two entries | 18,328 | 24,393 |
| Give the direct path one separate entry | 608 | 42,113 |

The two intermediate rows were exploratory builds. Interleaving three
forms displaced useful plans. A separate entry keeps the lookup bound
at two comparisons and raises the retained-plan bound from two to three.
Both final and previous runs exhausted at (11452, 64486, 68925, 0).

## Compare work at the same budget

Use the [raw process rows](totals.csv) from macOS arm64, OxCaml 5.4.0+ox
and Cubical `f92da774dd687f717fd0db4e095768e1b73c7a8f`. Each process
starts cold and uses one worker with native evaluation. The Woset
Simulation runs at 100M all stopped at the same resource limit (exit 3),
at origin 11459 with 64,495 solutions, 68,925 metas and 32 pending
constraints. The active runs saw 233,799 candidates and vetoed 2,953
observations for effects.

| Guard | Installs | Hits | Hit ticks | Allocated GB |
| --- | ---: | ---: | ---: | ---: |
| Previous | 14,610 | 128,544 | 4,440,600 | 31.124 |
| Depth alone | 4,288 | 138,866 | 4,843,158 | 31.008 |
| Selective inputs and separate entry alone | 8,719 | 158,294 | 5,190,830 | 31.007 |
| Both | 2,222 | 164,791 | 5,460,483 | 30.924 |

The two changes overlap. Adding the depth witness to the new input
policy saves another 6,497 openings. The tick column includes all
residual work at hits. In a separate differential run, all 164,791
returned values including blockers, remaining fuel and final depth
agreed with the ordinary kernel. The omitted prefixes accounted for
2,823,827 ticks, up from 2,383,896. All those ticks were still charged.
The workload therefore reaches the same checkpoint with fewer actual
operations. A successful check of the entire file remains open.

Take the median of each metric over three fresh processes in each
comparison, in A, B, B, A, A, B order. Units are decimal. The single
ablation rows in the CSV are for work counts only.

| Comparison | Variant | Instructions, G | Allocated GB | Peak RSS MB |
| --- | --- | ---: | ---: | ---: |
| row | previous | 202.777 | 31.124 | 1,112.29 |
| row | both | 202.280 | 30.924 | 1,110.38 |
| same binary | off | 206.334 | 32.249 | 1,111.74 |
| same binary | peak | 202.265 | 30.924 | 1,106.58 |

The previous-to-both comparison includes changes to the observation
driver, generated code layout and depth accounting. Median peak RSS
fell by 0.17% and 0.46% respectively, within the spread of individual
runs. This does not establish a reduction in live memory. Even bounded
guard entries can hold references to large graphs.

## Other Cubical roots

Each row has one process per variant. Compare the new active driver
to the previous active driver and to its own disabled mode. There is
no evidence here of a general instruction reduction. The three
completed roots had byte-identical standard output across variants.
All g runs stopped at (1778, 58381, 62353, 1), and p at
(6459, 107647, 112444, 0). On each of h and p the differential run
agreed on all 1,454 hits totaling 23,996 skipped opening ticks.

| Key | Root under Cubical | Status | Hits, previous → both | Instructions vs previous | vs off |
| --- | --- | --- | ---: | ---: | ---: |
| g | Algebra/Group/GroupPath | exhausted | 0 → 0 | +0.145% | +0.059% |
| h | HITs/SmashProduct/Hexagon | checked | 1,062 → 1,454 | +0.016% | +0.007% |
| p | HITs/SmashProduct/Pentagon | exhausted | 1,062 → 1,454 | +0.117% | +0.001% |
| b | Relation/Binary/Order/Woset | checked | 0 → 0 | +0.173% | +0.123% |
| s | Displayed/Subst | checked | 0 → 0 | +0.044% | −0.005% |

## Reproduction

Use a fresh disposable archive of each listed revision outside any
repository, the pinned compiler and Dune on PATH and `UPSTREAM` set
to the pinned Cubical root. Set `BENCH` to this directory's absolute
path. In each archive first apply the [original private driver](../2026_12_15_eval_jit_glue/trial.patch).

| CSV variant | Revision | Additional patches in order | TRIAL |
| --- | --- | --- | --- |
| previous | `326d5d24` | none | plan |
| depth | `326d5d24` | [depth_only.patch](depth_only.patch), [peak.patch](peak.patch) | peak |
| inputs | `63be5310` | [peak.patch](peak.patch) | plan |
| both, peak | `63be5310` | [peak.patch](peak.patch) | peak |
| off | `63be5310` | [peak.patch](peak.patch) | off |

For the final active binary run the following commands.

```sh
git apply "$BENCH/../2026_12_15_eval_jit_glue/trial.patch"
git apply "$BENCH/peak.patch"
dune build --root . --profile release -j 3 agda-oxide/bin/ag2o.exe
cp _build/default/agda-oxide/bin/ag2o.exe active.exe
TRIAL=peak /usr/bin/time -lp ./active.exe check --jobs 1 --eval-mode native \
  --diagnostics compact --max-steps 100000000 --include "$UPSTREAM" \
  "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

Use `TRIAL=verify` on the final binary to compare every hit with
ordinary evaluation from a copy of the incoming state. This mode
includes the depth witness and is excluded from cost measurements.
For the pilot use 35,000,000 steps. The `stats` fields are mode,
candidates, installations, hits, vetoes, hit ticks, comparisons,
credited opening ticks in verification and cumulative allocated bytes.
The `end` fields are origin, solved, metas and pending. A disabled
observation hook reports zero counters.
