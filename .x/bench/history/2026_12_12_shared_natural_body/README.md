# Sharing an index-independent natural result

Both release builds include the prepared scalar optimization at `6dad7074`.
The candidate adds the shared natural body rule. The compiler, host and
paired method match the [scalar leaf experiment](../2026_12_12_scalar_leaves/README.md).
All workloads alternate the Boolean input and check the tagged output.
`nat-shared` defines `a0 = 42` and a chain ending in `a95 = a94`, with
`main _ = a95`. The split control uses `main false = a95` and `main true = 7`.
Agda 2.8.0 with `--double-check` accepts `refl` at both inputs of the
shared chain and at both inputs of the earlier mixed Nat/Bool fixture.

| Workload | Iterations | Before ns | After ns | Before B | After B | Faster pairs |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `nat-shared` | 32,768 | 1,254 | 657 | 368 | 272 | 12/12 |
| `nat-literal` | 262,144 | 102.1 | 78.7 | 368 | 272 | 12/12 |
| `nat-split` | 65,536 | 689.7 | 686.1 | 392 | 392 | 9/12 |
| `known` (mixed family) | 131,072 | 91.39 | 91.39 | 384 | 384 | 6/12 |
| `prepare` (mixed family) | 131,072 | 110.46 | 110.84 | 616 | 616 | 5/12 |

The natural rows measure known-index specialization after checking source.
The median paired time reduction was 47.59% for the chain and 23.27% for
the literal. For fully fresh CLI processes running the same chain,
the false-input medians were 4.389 and 4.412 ms (11/31 faster), and the
true-input medians were 4.438 and 4.378 ms (21/31 faster).
[Batch samples](bench.csv) · [CLI samples](cli.csv)

To replay, copy the candidate's `.x/bench/bench.ml` into the baseline.
Build both as described in the scalar leaf experiment and run
`jit-trial WORKLOAD ITERATIONS` for each row. Use the source generated
by `nat-shared` as `trial.agda` for the CLI. Both Boolean inputs print `42`.
