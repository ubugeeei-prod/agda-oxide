# Copying signatures with closed record arguments

Compare `0f4954c2` and [closed substitution](../../../decisions/0836_closed_record_arguments.md)
on Darwin arm64 with the pinned OxCaml 5.4.0+ox development build.
Use fresh `agx check --jobs 1 --include "$src" "$path"` processes with
the pinned standard library source directory. Alternate order, drop one
warm-up pair per workload, and require success with the same exact line
of output, including the path and definition count. The elapsed time
includes starting `/usr/bin/time -lp` for peak resident bytes and
retired instructions. Other builds shared the machine.

Medians from the [raw pairs](times.csv) follow.

| Workload | Definitions | Pairs | Elapsed ms | Peak bytes | Instructions |
|---|---:|---:|---:|---:|---:|
| Closed record | 12 | 9 | 43.306 → 13.574 | 26,279,936 → 9,437,184 | −84.93% |
| Data.Nat.Properties | 2,099 | 9 | 414.642 → 417.688 | 96,632,832 → 96,468,992 | +0.07% |
| Data.Nat.Solver | 59 | 5 | 591.577 → 584.768 | 112,820,224 → 111,886,336 | −1.18% |

For the closed record use the `declarations 16` source in
[applied_modules_test.ml](../../../../agda-oxide/semantics/elab/declarations/applied_modules_test.ml)
under `module Large where` with builtin naturals renamed to ℕ and builtin
equality. At 10,000 steps the old build exhausts the budget and the new
one finishes. The table uses the default budget for both. The natural
properties control took 0.73% longer.

In a separate default-budget check of `Data.Rational.Solver` the baseline
exhausted its steps. The new build checked 59 definitions in 11.04 s with
333,774,848 bytes peak RSS. There is no equal-result timing comparison
for this module.
