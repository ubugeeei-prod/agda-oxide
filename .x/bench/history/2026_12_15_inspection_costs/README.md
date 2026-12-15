# Pricing inspection shortcuts

Compare work through the installation of meta 68856 in the Cubical
Woset Simulation prefix. The [earlier census](../2026_12_15_conversion_retries/README.md#follow-up-on-stuck-applications)
saw 230 matches in 108,460 attempts to prove reflexivity of the
arguments of stuck calls. This time retain the test, sample less
often after costly failures and start every inspection fresh.

## Spine sampling

The [runs](sampling.csv) use the same prefix with both private
EvalJIT hooks off. The first four samples alternate original (o)
and adaptive (s) in ABBA order. Arithmetic means follow.

| Metric | Original | Adaptive | Change |
| --- | ---: | ---: | ---: |
| Steps | 94,675,962 | 92,837,271 | −1.94% |
| Retired instructions | 175,388,057,211 | 175,170,418,797 | −0.12% |
| Allocated bytes | 29,025,306,416 | 28,907,355,960 | −0.41% |
| Peak RSS bytes | 464,314,368 | 465,330,176 | +0.22% |

The installation is an intentional interruption (exit 3), with
64,459 solutions, 68,888 metas and 32 pending entries at origin 11459.
The full root is still open. One separate pair (sy0, sy1) checked
all 141 definitions of [LogRel Symmetry](../2026_12_15_logrel_symmetry/README.md)
with identical output. Instructions increased 0.03%, allocated bytes
rose by 531,368 and peak RSS rose 4.16% in that pair. The modest
instruction differences and process peak memory are noisy.

## Reproduction

Use disposable archives of `fc4db09c` on macOS arm64 with the pinned
OxCaml 5.4.0+ox. Keep the frontend and the private measurement driver
fixed. Follow the [common setup](../2026_12_15_conversion_retries/README.md#reproduction)
including its five patches and then apply that directory's
`checkpoint.patch`. This is the original control. Add
[sampling.patch](sampling.patch) for the adaptive version. The patch
applies the evaluator change around the earlier private driver fields.
Rebuild the release executable in each archive.

Use the same command as the control there with `CUT=64459 TRIAL=off`
and **100,000,000** steps. Run a fresh process per row. For the sy
rows use the pinned absolute LogRel and standard library roots from
the main workspace, `CUT=0 TRIAL=off`, native mode, one worker and
the Symmetry command linked above. Instructions and peak resident
bytes use `/usr/bin/time -lp`. Allocated bytes are the driver's last
`stats` field. Completed roots leave the step and install fields blank.

## Keep expensive reads for a bounded number of admissions

Compare the original, sampling alone and the combined policy in
[three fresh processes per build](totals.csv). The first table above
records the first two pairs. The following columns are medians of
all three samples (o1–3, s1–3 and r1–3).

| Policy | Steps | Instructions | Allocated bytes | Peak RSS bytes |
| --- | ---: | ---: | ---: | ---: |
| Original | 94,675,962 | 175,399,140,018 | 29,025,306,416 | 460,947,456 |
| Sampling | 92,837,271 | 175,197,309,999 | 28,907,355,960 | 464,814,080 |
| Both | 91,971,589 | 173,797,864,588 | 28,608,082,664 | 453,951,488 |

Against sampling alone the combined policy saved 865,682 steps,
0.80% of instructions and 1.04% of allocation. The two changes
together saved 2.86% of steps, 0.91% of instructions and 1.44% of
allocation against the original. Median RSS fell 1.52% against the
original. The sample ranges overlap. In particular this does not
guarantee lower peak memory than the [earlier pilot](../2026_12_15_conversion_retries/README.md#cost-of-the-policy-through-the-same-installation).

### Retention survey

Keep the front entry when its completed body cost at least 262,144
steps and the incoming body was cheaper. Limit how often this can
happen to a single entry. Vary the number of rotating entries and
the protection limit. In the [instrumented survey](survey.csv) each
run uses a fresh process, and the policy applies throughout checking.

| Ways | Limit | Steps between installs | Protected hits | Final table words | Words released |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 0 | 19,379,260 | 0 | 2,840,899 | 43,735 |
| 4 | 16 | 19,421,300 | 7 | 2,866,010 | 39,913 |
| 4 | 64 | 18,511,247 | 6 | 2,870,156 | 42,601 |
| 4 | 256 | 18,531,832 | 6 | 2,861,293 | 36,057 |
| 3 | 64 | 20,720,115 | 10 | 2,854,013 | 28,070 |
| 2 | 64 | exhausted before the second installation | | | |

The interval with four ways and 64 holds is 4.48% shorter than
with sampling alone. Reducing capacity to three saves some memory
at the cost of more work even before interval entry. With sampling
alone 876 Inspect probes cost 3,857 steps and two succeeded. With
both changes 843 probes cost 3,714 steps and three succeeded.

The last two columns measure the end of inspection 32, the weak
extensionality comparison, before control returns to the enclosing
solver. [All sampled exits](owners.csv) cover inspections costing
over 500,000 steps. Measure the table's distinct reachable words
with `Obj.reachable_words`, collect twice to check stability, clear
only the completed table, collect again and subtract live words.
The repeat collections differed by 24 words. The graph reachable
from the table grew in several places, particularly inspection 31.
Most of that graph remains live through other roots. These are exit
samples, not a high water mark. The observer uses a boxed option and
two extra integers for every policy. The integrated table removes
the option box to pay for the two integers.

### Other inputs and fixed budget

The original and combined builds completed Woset (ob, bb), Subst
(os, bs), Hexagon (oh, bh) and Symmetry (sy0, sy4 and sy2, sy3)
with byte-identical output. Instructions changed by −0.46%, −0.15%
and +0.04% on the first three. On Symmetry the paired changes were
+2.21% and +0.15%. The combined build allocated eight fewer bytes
than sampling alone on that input. These pairs offer little evidence
of a speedup there. At the natural 100M limit the original and
combined builds stopped at origin 11570 with 64,473 and 64,475
solutions respectively (lim0, lim2). Neither completed. The rows
cover different work and should not be compared as equal prefixes.

### Reproduce the second experiment

Start at the adaptive driver above and apply [retention.patch](retention.patch)
for the combined runs. For lim0 and lim2 use `CUT=0` without a
diagnostic interruption. Use the [same three Cubical controls](../2026_12_15_eval_jit_warmup/README.md#fixed-budget-comparison)
with `CUT=0`. For the survey use [survey.patch](survey.patch) on the
adaptive driver alone. Set `WAYS` and `LIFE` from the table and
`PROFILE=0`. Use `PROFILE=2` on the original four-way FIFO survey
to include the first 80,000 opening samples. The `survey` fields
follow survey.csv after solved. The `owner` fields follow owners.csv
after policy. The survey and subsequent instrumentation run outside
the timed comparisons.
