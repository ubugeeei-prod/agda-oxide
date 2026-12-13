# Shared subterms in Circle.Induction

Keep the 30-second corpus deadline. At 68cc7ec9 and 1e210ea7 the
TypeTopology input `SyntheticHomotopyTheory/Circle/Induction.lagda`
exceeded it. In a separate run with the default work budget, a
40-second CPU limit stopped both binaries. Peak RSS reached
11,704,352,768 and 11,684,675,584 bytes respectively. Neither invocation
produced a typing verdict.

Run `agx check --diagnostics compact --include ROOT FILE` with ROOT
set to the pinned TypeTopology source directory and FILE to the
path under ROOT. Use a bounded process for this experiment. On Apple
Silicon macOS the sampled stacks repeatedly visited Rename.rename_with,
flexible and rename_spine while checking an inferred local declaration.
The most frequent sampled leaf frames were in garbage collection.

## Trials at 1e210ea7

An experimental per-solution Recent table keyed by value identity
and binder depth started after 4,096 non-leaf visits. Each subsequent
visit charged a step. Rewriting and operand capture bypassed the table.
With `--max-steps 2000000` both binaries exhausted their budgets.
The original used 4.81 CPU seconds in user space and peaked at
1,633,386,496 bytes. The trial used 1.09 seconds and 209,305,600 bytes.
Charging visits also changes how much work fits in that budget.

At five million steps, a 12-second CPU limit stopped the same trial
at 2,330,935,296 bytes. Replacing the fixed table with the existing
Quoted table and rotating overflow also hit the CPU limit at
2,483,666,944 bytes. The original hit a shorter eight-second CPU
limit at 2,704,801,792 bytes. These are single observations with
different work and cutoff points.

Neither prototype established equal completed output. Keep both out
of production. It remains open how much of the expansion comes from
distinct values and how much from missed sharing. A useful follow-up
would count distinct inputs and constructed term nodes in one attempted
solution before choosing a representation or a work bound.
