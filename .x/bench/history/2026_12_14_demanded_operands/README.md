# Demanded operands

[Evaluator](../../../../agda-oxide/semantics/core/eval/eval.ml) · [Decision](../../../decisions/1323_demanded_operands.md)

The baseline is a release `ag2o` at `caea863b`. The candidate is the
same commit with the demand calls applied. Both were built with OxCaml
5.4.0+ox on a loaded arm64 macOS machine, with load averages of 25–50.
Each check used `ag2o check --jobs 1 --diagnostics compact`, and the
figures come from `/usr/bin/time -lp`. Instruction counts of the same
binary varied by up to 5% between runs under this load. The Cubical
rows therefore come from runs interleaved with the baseline, and each
shows the minimum of three.

## Discarded recursive calls

`Dup<n>` is the module in the decision record, with `test : f n ≡ 0`.
`LisDup` is the longest increasing subsequence playground example with
the clause that
[1296](../../../decisions/1296_playground_examples.md) had to rewrite:
`longest (s ∷ ss) = select (increasing 0 s) (longer s (longest ss)) (longest ss)`.

| Input | Baseline | Instructions | Candidate | Instructions | Peak RSS (MB) |
| --- | --- | ---: | --- | ---: | ---: |
| `Dup20` | checked | 2,078,229,799 | checked | 65,566,171 | 18.8 → 10.7 |
| `Dup30` | budget exhausted | 63,990,722,380 | checked | 52,092,578 | 19.9 → 10.7 |
| `Dup60` | — | — | checked | 52,353,289 | 10.8 |
| `Dup1000` | — | — | checked | 54,218,361 | 12.5 |
| `LisDup` | budget exhausted | 73,132,641,054 | checked | 95,629,789 | 19.3 → 17.6 |
| LIS example with the helper | checked | 80,403,077 | checked | 82,504,866 | 17.5 → 17.4 |

## Unaffected work

| Module | Baseline instructions | Candidate instructions | Change | Peak RSS (MB) |
| --- | ---: | ---: | ---: | ---: |
| `Cubical.Data.Int.Properties` | 51,594,289,699 | 51,729,301,310 | +0.26% | 434.8 → 451.2 |
| `Cubical.Algebra.AbGroup.Base` | 48,034,860,257 | 48,094,944,613 | +0.13% | 387.8 → 383.7 |
| `Cubical.Foundations.Prelude` | 189,696,128 | 184,772,384 | −2.60% | 21.9 → 21.9 |
| `.x/fixtures/owned/nat.agda` | 47,299,459 | 48,826,481 | +3.23% | 9.3 → 9.4 |
| `.x/fixtures/owned/natural_limit.agda` | 50,525,949 | 52,255,327 | +3.42% | 10.3 → 10.3 |

The Prelude decrease is within the variation of a single binary. The two
owned fixtures are dominated by start-up. Their extra 1.5 M instructions
come from the fixed cost of building demand plans for every installed
tree and scanning each function once for demand sites.

Before demand dispatch was limited to leaves with demand sites, the
evaluator checked the head of every application. It retired 4.4% more
instructions on both `Int.Properties` and `AbGroup.Base`. Checking only
before an operand that costs work raised that to 5.9%. Making the head
search closure-free lowered it to 3.9%. The gated version measured here
pays one comparison per application outside those leaves.

## `Cubical.Algebra.Group.GroupPath`

Both builds exhaust the default budget. The first pair of runs was made
while eight other checks ran, and it recorded only the maximum resident
set. In that pair the baseline retired 200.0 G instructions with 682 MB
and the candidate 189.5 G with 1,445 MB. Two later interleaved pairs also
recorded the peak memory footprint. Both pairs reach the same exhaustion:

| Build | Instructions | Peak RSS (MB) | Peak footprint (MB) |
| --- | ---: | ---: | ---: |
| baseline | 190,898,261,232 | 1,515.6 | 1,522.5 |
| candidate | 188,539,089,690 | 1,454.7 | 1,449.5 |
| baseline | 188,818,606,523 | 1,526.6 | 1,521.5 |
| candidate | 188,513,801,083 | 1,454.2 | 1,449.0 |

In these pairs the candidate used 4.8% less memory than the baseline. The
682 MB figure was therefore an artifact of the first measurement and not
a property of the baseline. A probable cause is memory pressure
from the other checks, which can shrink the resident set without changing
the footprint. Lines 1–152 of the module, which stop before
`uaCompGroupEquiv`, reached 1,165 MB with the baseline and 1,142 MB with
the candidate. In the same interleaved runs the peak footprint of
`Int.Properties` was 445.6 and 445.4 MB with the baseline and 447.8 and
448.2 MB with the candidate. `AbGroup.Base` used 386.0 and 387.5 MB with
the baseline and 387.2 and 386.6 MB with the candidate.

The plans retain only references to existing tree and body terms. A
`Demand_call` plan holds one node per mirrored tree node, plus an
immutable branch array per split. Deferred cells are allocated per call
and are reachable only from that call's frames.

With `--max-steps 1000000000`, both the
baseline (1.918 T instructions, 8.71 GB) and the ungated prototype
(1.959 T, 8.39 GB) still exhausted the budget. The gated candidate was
not rerun at that budget. A 25-second sample of the baseline during
the check spent most of its time in GC, unification trials, `quote_shared`
and termination checking. None of these is a discarded operand, so
demand calls do not address this module.

## Differential

Cubical f92da774 has 1,257 modules. 409 of them are
`Cubical.Algebra.Group.GroupPath` or import it transitively, and both
builds fail on that module. The sample took every third module of the
other 848, in sorted order, plus every 80th module of the 409 and the
three modules above. Each module was checked by a separate process with
`--include` set to the Cubical root. The run stopped after 186 of the
290 sampled modules had a result from both builds.

| Result | Modules |
| --- | ---: |
| Checked by both, same first line | 173 |
| Failed in both, same first line | 13 |
| Changed | 0 |

Nine of the 13 failures exhausted the budget, two left an implicit
argument unsolved, one reported a type mismatch and one a literal out of
range. Over the 173 checked modules, the candidate retired 0.52% more
instructions in total. These runs were not interleaved with the baseline,
and the per-module ratio ranged from 0.949 to 1.067.
