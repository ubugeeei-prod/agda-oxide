# Elaboration sessions and module loading

[Decision 1602](../../../decisions/1602_elaboration_sessions.md) · [Elab](../../../../agda-oxide/semantics/elab/driver/elab.ml)

Compare `f6d168a27` with the same tree after the three-way split.
Use pinned OxCaml 5.4.0-ox9, Dune 3.22.2, the release profile and one
build job on a shared Apple M5 Pro running macOS 26.4.1. Run one process
at a time, discard a warmup pair and alternate which build goes first.
Each row below summarizes 12 pairs. Report the median percentage change
within pairs. Positive numbers mean higher cost.

## Checking in memory

Repeat the [import suite comparison](../2026_12_15_imports_scope/README.md)
with the same 42 positive and negative cases. Compare full output.
Repeat the [evaluator comparison](../2026_12_15_eval_modules/README.md)
with the fixed `eval.agda` input and its loader from that trial. Each
`Check.run` accepted 1,196 declarations, retained 99,722,746 steps and
emitted no warnings. Warm each workload once and collect a full major
cycle before measuring CPU time and allocated bytes per pass. Measure
two passes per sample for imports and one per mode for the evaluator.

| Workload | Median CPU ms before → after | CPU change | Slower pairs | Bytes in either build |
| --- | ---: | ---: | ---: | ---: |
| [Imports](imports.csv) | 84.45 → 85.34 | +0.87% | 7 | 173,662,024 |
| [Reference](check.csv) | 177.59 → 175.22 | −1.00% | 4 | 244,274,312 |
| Cached | 180.23 → 177.43 | −1.35% | 3 | 244,303,000 |
| Native | 179.03 → 176.82 | −1.49% | 5 | 244,303,048 |
| Projection | 176.16 → 178.57 | +1.50% | 7 | 244,539,680 |

## Command line

Use the same `ag2o check --jobs 1` flags, standard library v2.4,
step-limited evaluator input and malformed byte sequence as the evaluator
comparison. Every pair matched on exit status, stdout and stderr bytes.
Record elapsed time and child CPU time, plus retired instructions and
peak resident memory from macOS `time -lp` in [the samples](cli.csv).

| Input | Exit | Wall time | CPU time | Instructions | Peak RSS |
| --- | ---: | ---: | ---: | ---: | ---: |
| Data/Nat/Properties.agda | 0 | −1.95% | +0.63% | +0.03% | +0.08% |
| Step limit | 3 | −4.39% | −1.32% | −0.11% | +0.46% |
| Malformed input | 1 | −17.78% | −3.14% | −0.14% | +0.45% |

The shared machine showed substantial elapsed time variation. Six of
the twelve standard library pairs were slower. These samples establish
equal outputs and unchanged in-memory allocation across the measured
inputs. They do not establish a speedup.
