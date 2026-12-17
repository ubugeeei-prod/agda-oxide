# Natural-number specifications after two evaluator fixes

The [self-hosting report](../2026_12_16_self_hosted_specifications/README.md)
found ag2o slower than Agda 2.8.0 only on the `lib/natural` and
`lib/nat128` specifications. Two changes address the two causes, recorded
in [decision 2379](../../../decisions/2379_natural_specification_costs.md):

- `c1b3fd494` stops the kernel from evaluating every argument of a
  non-dependent application when it re-checks a with-function type;
- `e86ff4bec` returns the single constructor of a closed call whose result
  type has one constructor without fields, instead of running its clauses.

## Method

Same host class and protocol as the self-hosting report: a Blacksmith
Testbox (AMD EPYC, 32 vCPU), release build of `e86ff4bec`, each
specification checked from source in a fresh process with `--jobs 1`,
10 samples, median CPU time (user + system). The Agda column is the
median of the earlier report's three samples on the same host class;
Agda's code did not change. [per_file.csv](per_file.csv) has every
sample of this run for all 380 specifications that checked under the
harness. The 17 files under `agda-oxide/editors/examples`, added after the
earlier report, need the editor workspace and are not part of either
comparison.

## Results

| Specification | Agda 2.8.0 | ag2o before | ag2o after |
| --- | ---: | ---: | ---: |
| `natural_digits` | 0.46 s | 1.51 s | 0.22 s |
| `natural_arithmetic` | 1.13 s | 1.52 s | 0.23 s |
| `natural_division` | 1.60 s | 1.54 s | 0.24 s |
| `natural_words` | 1.47 s | 1.56 s | 0.27 s |
| `natural` | 2.62 s | 3.39 s | 2.08 s |
| `nat128_limbs` | 0.47 s | 0.05 s | 0.01 s |
| `nat128` | 1.11 s | 3.24 s | 0.02 s |

Over the 331 specifications of the earlier report, ag2o's total CPU time
fell from 15.3 s to 5.8 s, against Agda's 86.9 s: from 5.7 to 14.9 times
less. The per-file median ratio is 16.5 (the earlier 17.9 came from a
different run; most files did not change and differ by noise at a few
milliseconds).

`natural` remains the slowest file and the only one within a factor of
two of Agda. Its cost is `ToString.render-value`: the symbolic
`Base.pow d 9` unfolds into a normal form that grows with each factor of
`2 + d`, and elaboration, meta solutions and termination checking all
traverse it. Agda keeps the call folded. Folded readback with memoized
calls ([decision 2308](../../../decisions/2308_folded_readback_trial.md))
addresses this class.

## Reproducing the repro cases

`w256.agda` from decision 2379 (a with-abstraction over
`256 * (r + 256 * decode rs)`) took 3.09 s user before `c1b3fd494` and
0.33 s after on an Apple M-series host under load; Agda takes 0.11 s.
With the literal at 1024, ag2o before the fix did not finish in ten
minutes and Agda took 0.12 s.
