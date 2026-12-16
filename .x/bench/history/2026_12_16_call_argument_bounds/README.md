# Bound a live retained call by its arguments

Compare base (bb33bff6f) with arguments (the same tree plus
[2300](../../../decisions/2300_call_argument_bounds.md)). Both use the
release profile on the remote Testbox with 32 vCPUs and Ubuntu 24.04,
Cubical f92da774 and one job per fresh process. Hardware counters are
unavailable on that virtual machine, so the tables report checker
steps, peak RSS and user CPU.

## Locating the cost

A diagnostic build printed the OCaml call stack every 16,384 steps
while checking GroupPath on a62884760. Of 2,438 samples, 614 stopped
in `variable_bound`, which bounds the free variables of a transport
line before `open_record_line` opens it. Most came through the spines
of retained calls whose images the walk forced. The same sampling put
304 samples in `remember_call`, 469 in the argument charge of
`apply_global` and 77 in `Pragmas.mentions`.

## Steps

Each [limit](limits.tsv) is the smallest of 15 parallel probes per
round that let the file check, after four rounds. `gp206` keeps the
first 206 lines of GroupPath.agda and `gpfull` the whole file, each with
the module renamed. `lb2` keeps lines 1–54 and 139–150 of GroupPath,
then lines 208–251 with `pre-PathPGroupHom` turned into a parameter of
the anonymous module, since Cubical's `--safe` flag excludes a
postulate. Agda 2.8.0 accepts `lb2`.

| Input | Base | Arguments | Change |
| --- | ---: | ---: | ---: |
| gpfull | 36,398,303 | 35,090,632 | −3.59% |
| gp206 | 27,886,959 | 27,243,029 | −2.31% |
| IsomorphismTheorems | 33,351,134 | 32,527,156 | −2.47% |
| lb2 | 2,828,967 | 2,845,756 | +0.59% |

## Equal outputs

All [runs](runs.tsv) exited zero with identical stdout per input.
GroupPath ran in ABBA and then BAAB order, IsomorphismTheorems in ABBA
order and each control once per build. Percentages compare arithmetic
means.

| Input | Peak RSS | User CPU |
| --- | ---: | ---: |
| GroupPath | +9.00% | +0.23% |
| IsomorphismTheorems | −7.92% | 0.00% |
| IterativeSets/Sigma | +0.57% | 0.00% |
| IterativeSets/OrderedPair | +0.20% | 0.01 s |
| IterativeSets/Sum | +0.20% | 0.01 s |

Peak RSS repeated to within 0.1 MB between runs of a build, so the
GroupPath increase and the IsomorphismTheorems decrease are real.
User CPU did not change beyond the 10 ms timer resolution. The new
build checks all 857 modules of
[the latest coverage list](../2026_12_16_sum_equivalence/checked.txt)
with 32 jobs, and the native suites pass.
