# Read solution types without evaluating skipped domains

Compare main (73b17dc54ef4630d70db65de43e83527c7d16a72) with spine
(the same commit plus [2283](../../../decisions/2283_lazy_spine_types.md)).
All runs used the dedicated 32-vCPU Linux Testbox with the pinned
OxCaml release profile, Cubical f92da774 and one job per process.
The Testbox does not expose hardware counters, so this record uses
checker steps, peak RSS and CPU time instead of retired instructions.

## Steps per definition

A local probe printed the remaining budget after each declaration of
the full GroupPath file, renamed to gpF. The probe does not change the
step count and was not committed. Lines are the last line of each
definition in GroupPath.agda. The tail from line 207 is lane C's
scope. Agda 2.8.0 reports `--profile=definitions` times for the
reduced module gpT, described below, on the shared M5 Pro.

| Line | Definition | main | spine | Agda 2.8.0 |
| ---: | --- | ---: | ---: | ---: |
| 153 | uaCompGroupEquiv | 10,605,962 | 10,605,433 | — |
| 202 | PropTrunc→Group (coh-coh) | 24,687,154 | 24,686,107 | — |
| 220 | pre-PathPGroupHom | 28,418,578 | 23,443,362 | 119 ms |
| 234 | PathPGroupHom | 632,615 | 632,615 | 61 ms |
| 240 | PathPGroupHomₗ | 3,883,236 | 2,633,126 | 87 ms |
| 247 | PathPGroupHomₗ' | 897,539 | 896,695 | 103 ms |
| 258 | PathPGroupHomᵣ | 3,814,679 | 2,636,336 | 78 ms |
| 265 | PathPGroupHomᵣ' | 338,401 | 337,557 | 92 ms |
| | whole module | 90,196,268 | 82,781,546 | |

## Fresh processes

For gpT, retain lines 1–54, 139–150, 159–170 and 207–268 of
GroupPath.agda in order and rename the module to gpT. SHA-256 is
c26d1858ea5a14474066769058ad454bb4859148a78727dd77f0b8fca0f1f292.
Agda 2.8.0 accepts it. The [raw samples](runs.tsv) follow ABBA order.
Every run exited zero and both builds printed identical output for each
input. The table compares arithmetic means of two runs per build.

| Input | Peak RSS | User CPU | Wall |
| --- | ---: | ---: | ---: |
| GroupPath | −0.72% | −3.03% | −3.16% |
| gpT | −8.47% | −13.50% | −11.94% |
| Sigma | +0.10% | −3.16% | −2.04% |
| OrderedPair | −1.67% | −1.12% | −1.08% |
| Sum | −0.48% | −1.05% | +1.02% |
| Univalence | +0.99% | +0.02 s | 0.00% |
| MorphismProperties | −0.93% | +0.89% | 0.00% |

Univalence takes 0.03–0.05 s of user time, close to the timer resolution.

## After path eliminators

[Path eliminators](../2026_12_16_path_eliminators/README.md) landed
while this change was under test. Rebased onto that commit
(f77218b94), the same probe gives 39,938,602 steps for the whole
module before and 39,452,733 after (−1.22%). `pre-PathPGroupHom` falls
from 5,485,482 to 5,008,672. `PathPGroupHomₗ` and `PathPGroupHomᵣ`
stay near 1.0 million steps each, because the retained path calls now
keep the expensive solution types folded.

The 825 accepted modules of the [GroupPath record](../2026_12_16_group_path/checked.txt)
checked with 32 jobs in 256.69 s before and 257.17 s after. Both
reports list 825 checked modules with identical lines.
