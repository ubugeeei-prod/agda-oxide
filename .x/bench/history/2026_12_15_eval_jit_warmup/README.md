# Admit repeated transport inspections

On the 100M-step Woset Simulation prefix, the new private EvalJIT
driver retired **0.67% fewer instructions** and allocated **1.04% fewer bytes** than the [previous transport driver](../2026_12_15_eval_jit_consumers/README.md).
Peak RSS **grew 3.20%**. The checker exhausted its budget. None of
the seven other roots opened a comparison table. That did not lead
to a consistent whole-process improvement on those roots.

## Which comparisons to observe

The [survey](survey.patch) records each eligible visit to the old
four-entry table. In Woset, 16 inspections produced 196 attempts and
no hits. The other 75 produced all 800,812 hits. In Quiver, 76 of
80 inspections accounted for 7,404 attempts without a single
installation. Counting candidates alone would keep much of this
work. Count consecutive comparisons whose ordinary cost lies in
the existing 1 to 64 tick installation window instead.

The estimates below count all visits **after** each inspection first
met the threshold. Count a past hit only if its originating
installation was also after the threshold. This estimates opportunity
from the old trace. Eviction can differ in a fresh table.

| Threshold | Woset attempts | Woset hits | Sheaf attempts | Quiver attempts |
| --- | ---: | ---: | ---: | ---: |
| None | 1,640,230 | 800,812 | 125 | 7,529 |
| 16 visits | 1,638,834 | 800,791 | 66 | 6,334 |
| 256 visits | 1,620,834 | 797,620 | 0 | 0 |
| 16 equal head patterns in a row | 1,410,674 | 693,940 | 0 | 6,268 |
| 16 short comparisons in a row | 1,638,834 | 800,791 | 4 | 4 |
| 32 short comparisons in a row | 1,637,634 | 800,785 | 0 | 0 |

The [warmup driver](warmup.patch) uses the last policy. The first
32 samples retain no operand and record no depth. Admission only
permits observation of the next candidate. Every installation
and hit still requires the [usual guards](../../../../agda-oxide/jit/eval/README.md#specialize-repeated-transport-comparisons).
The face and base comparisons remain live.

## Bound lookup after admission

With four entries the live run agreed with the final trace estimate.
This alone **increased** Woset instructions by 0.26% across three
paired runs. It removed only 2,596 attempts and lost 27 hits. The
steady-state table matters more here.

Table variants below all wait for 32 short samples. Single observations
help select a design. Small differences between them do not establish
a ranking. Each ring replaces its oldest installation. Shape splits
pairs according to whether either lambda body is a variable. Adding
level groups uses the low bits of the binder level. The lookup checks
just one ring and still compares the complete ordered key.

| Variant | Selector | Rings × probes | Hits | Replaced ticks | Instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| warm, median | none | 1 × 4 | 800,785 | 6,994,475 | 193,578,572,905 |
| larger | none | 1 × 8 | 888,076 | 7,445,477 | 192,525,328,632 |
| wide | none | 1 × 32 | 1,029,108 | 8,265,935 | 192,930,308,991 |
| pair | shape | 2 × 8 | 947,727 | 7,624,430 | 192,948,212,575 |
| split | shape and parity | 4 × 4 | 945,865 | 7,562,071 | 192,533,331,131 |
| compact | shape and parity | 4 × 8 | 1,034,610 | 8,235,451 | 191,730,702,323 |
| reuse | compact with mutable slots | 4 × 8 | 1,034,610 | 8,235,451 | 192,023,386,427 |
| split8 | shape and four levels | 8 × 8 | 1,038,064 | 8,267,563 | 191,748,708,830 |

Keep the four rings of eight immutable versions. Doubling capacity
added only 3,454 hits. Updating slots in place saved 43,097,248
allocated bytes but retired more instructions. A warm inspection
can now hold 128 direct operand references, up from 16. The size
of the reachable graphs varies. The four-entry warmup pilot also
raised peak RSS by 2.36%, so this experiment does not isolate how
much of the RSS increase comes from retention.

## Fixed-budget comparison

[Raw samples](totals.csv) include startup, ordinary evaluation, guards,
installation, fallback and GC. Comparison 1 alternates previous, final,
final, previous, previous, final. Medians for Woset Simulation follow.

| Metric | Previous | Final | Change |
| --- | ---: | ---: | ---: |
| Instructions | 193,060,638,813 | 191,775,902,353 | −0.67% |
| Allocated bytes | 29,199,782,304 | 28,895,031,936 | −1.04% |
| Peak resident bytes | 1,077,411,840 | 1,111,851,008 | +3.20% |
| Reused prefixes | 800,812 | 1,034,610 | +29.20% |
| Ticks replaced by charges | 6,994,616 | 8,235,451 | +17.74% |

The 1,240,835 extra ticks measure skipped evaluation work. They still
consume the original budget. Both variants stopped at origin 11459
with 64,495 solutions, 68,925 metas and 32 pending constraints.
Both retained 164,791 Glue hits.

Comparison 2 uses one pair per other root. The three completed
roots gave byte-identical standard output. On exhaustion all four
stop counters agreed. A zero candidate count means there was no
transport prefix work to remove. The small positive and negative
instruction differences also include cross-binary variation.

| Key | Path under Cubical | Result | Old attempts / hits | New tables | Instructions | Peak RSS |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| w | Relation/Binary/Order/Woset/Simulation | exhausted | 1,640,230 / 800,812 | 75 | −0.67% | +3.20% |
| g | Algebra/Group/GroupPath | exhausted | 0 / 0 | 0 | +0.017% | +0.50% |
| h | HITs/SmashProduct/Hexagon | checked | 16 / 5 | 0 | +0.028% | +1.23% |
| p | HITs/SmashProduct/Pentagon | exhausted | 16 / 5 | 0 | −0.139% | −2.24% |
| b | Relation/Binary/Order/Woset | checked | 0 / 0 | 0 | +0.190% | +0.06% |
| s | Displayed/Subst | checked | 0 / 0 | 0 | −0.0004% | −0.02% |
| c | Categories/DistLatticeSheaf/Base | exhausted | 125 / 8 | 0 | −0.014% | −0.04% |
| q | Data/Quiver/Reachability | exhausted | 7,529 / 8 | 0 | −0.037% | +0.22% |

Comparison 3 uses one Woset run per mode **in the same final
binary**. Against Glue alone, enabling transport prefixes reduced
instructions by 4.22%. Against both hooks disabled, enabling both
reduced instructions by 7.12% and allocated bytes by 10.40%.
Comparisons 4 and 5 record the warmup-only experiment and ring
pilots above.

## When the work recurs

[Shorter runs](windows.csv) use one pair per Woset budget. All stopped
at the same four counters within each pair. Every final hit was
recomputed in an additional run. At 10M the old driver had already
opened tables but had never reused a prefix. At 35M and 70M the
extra work avoided is visible in both instructions and allocation.

| Budget | Previous hits | Final hits | Final tables | Instructions | Allocated bytes |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1M | 0 | 0 | 0 | −0.516% | +32 bytes |
| 10M | 0 | 0 | 0 | +0.039% | −10,912 bytes |
| 35M | 208,761 | 272,150 | 24 | −0.770% | −0.947% |
| 70M | 595,579 | 757,462 | 64 | −1.076% | −1.173% |

## Differential checks

A separate run checked all 1,034,610 Woset hits in place against
ordinary comparison. The observer checks completion, fuel, depth,
replay requests, solution count, pending list identity, capture
delay and eligibility. The combined audit also checked all 164,791
Glue hits against ordinary evaluation on snapshots, comparing
structural values, fuel and depth. Repeating the combined audit on
`6527d3f8` after the frontend updates gave the same counts and
stopping state. No mismatch was reported.

The [Agda model](../../../../agda-oxide/jit/eval/transport_prefix.agda)
counts down remaining samples and proves preservation given key and
read stability. The [native suite](../../../../agda-oxide/jit/eval/transport_prefix_test.ml)
exercises the actual counter, eviction, guards and failure paths.
A proof relating every observed native comparison to this model
remains open.

## Reproduction

Use the pinned OxCaml 5.4.0+ox and Dune with Cubical
[`f92da774dd687f717fd0db4e095768e1b73c7a8f`](https://github.com/agda/cubical/tree/f92da774dd687f717fd0db4e095768e1b73c7a8f).
Each sample runs a new native process with one worker on a shared
macOS arm64 machine. Retired instructions and peak resident bytes
come from `/usr/bin/time -lp`. Cumulative allocated bytes come from
the driver's exit callback. Use separate processes for observation
counters. Elapsed times are excluded.

Use disposable archives of `961e153d` for both drivers to keep frontend
and imports fixed. Set `BENCH` to the absolute path of this directory,
`REPO` to the current repository and `UPSTREAM` to the Cubical checkout.
In each archive first apply the preceding driver patches in order.

```sh
git apply "$BENCH/../2026_12_15_eval_jit_glue/trial.patch"
git apply "$BENCH/../2026_12_15_eval_jit_inputs/peak.patch"
git apply "$BENCH/../2026_12_15_eval_jit_consumers/prefix.patch"
```

Build the previous driver here. For the final driver, additionally run

```sh
git -C "$REPO" archive 6527d3f8 agda-oxide/jit/eval | tar -x
git apply "$BENCH/warmup.patch"
```

Build and measure in each archive, varying root and budget as above.

```sh
dune build --root . --profile release -j 3 agda-oxide/bin/ag2o.exe
TRIAL=peak /usr/bin/time -lp _build/default/agda-oxide/bin/ag2o.exe \
  check --jobs 1 --eval-mode native --diagnostics compact \
  --max-steps 100000000 --include "$UPSTREAM" \
  "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

Use the [previous modes and fields](../2026_12_15_eval_jit_consumers/README.md#reproduction).
Use `count` for counters, `check` to also recompute all prefix hits
and `verify` to include the Glue audit. The additional `gate` line gives
completed cold comparisons and tables created. In the CSV, previous
table counts come from distinct owners in the survey. Exit 3 means
a resource limit here. Only exit 0 counts as a checked root.

To reproduce the survey, apply [`survey.patch`](survey.patch) to a
copy of the previous driver before building. Run with `TRIAL=count`.
A `trace` line gives owner, one-based visit, elapsed inspection ticks,
whether a lambda table exists, binder level, event, charged ticks and
four heads in order (families then levels). Event −1 means no
installation or hit, zero means installed, and a positive event names
the originating visit. The head pattern uses `v` for variable, `a`
for application, `p` for projection, `l` for another lambda body and
`x` for another value. Exclude the tracing build from measurements.
