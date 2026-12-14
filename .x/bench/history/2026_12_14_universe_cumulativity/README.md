# Universe cumulativity

[Decision 1359](../../../decisions/1359_universe_cumulativity.md)

The owned suite now matches pinned Agda on all nine cumulativity cases
and on the two-level coercion case. This advances seven previously
unsupported cases. The n-ary example and two-level coercion check in
the reference, cached, native and projection evaluators.

The 11 pinned upstream cases under `Succeed` and `Fail` whose source
contains a leading `--cumulativity` option agree on nine accept/reject
outcomes. All seven negative cases reject. `Issue4090` and
`Issue4203` check. The successful Agda cases `Cumulativity` and
`CumulCat` reach an unsolved metavariable in a generalized signature.

## Equal-output controls

Compare development builds at `6f43a03c` and with this change on macOS
arm64, using OxCaml 5.4.0+ox. Invoke `ag2o check --jobs 1
--diagnostics compact` on each input group.

- With the pinned standard-library `src` as include root, check
  `Data.Nat.Properties` and `Function.Bundles` together.
- With the pinned Cubical package as include root, check
  `agda-oxide/semantics/core/eval.agda`, `Cubical/Core/Glue.agda`
  and `Cubical/Core/Primitives.agda` together.

Each group used [15 measured pairs](samples.csv). Discard one warmup
pair and compare stdout byte for byte. In both builds the counts
were 2,099 and 1,021 definitions for the first group, and 1,183, 21
and 11 definitions for the second. Native and standard-library checks
ran on the same host during sampling.

| Group | Build | Median wall seconds | Median peak RSS bytes | Median retired instructions |
| --- | --- | ---: | ---: | ---: |
| Standard library | Baseline | 0.60 | 99,778,560 | 3,868,190,273 |
| Standard library | Changed | 0.70 | 100,155,392 | 3,883,041,041 |
| Cubical | Baseline | 0.15 | 40,222,720 | 1,338,458,625 |
| Cubical | Changed | 0.17 | 40,271,872 | 1,340,814,956 |

Median retired instructions rose by 0.38% in the standard-library group
and 0.18% in the Cubical group.
