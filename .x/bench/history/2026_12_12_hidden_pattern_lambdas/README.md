# Pattern lambdas following a written implicit

On Darwin arm64 with OxCaml 5.4.0+ox compare the development build at
`e8189882` plus decisions [0871](../../../decisions/0871_universe_transport.md)
and [0872](../../../decisions/0872_partial_application_lambdas.md)
with [resuming operand planning](../../../decisions/0877_hidden_pattern_lambdas.md).

The safe control module imports the built-in Bool and List. Repeat
the test definition 64 times with distinct numeric suffixes. Fixing
the codomain in the helper lets both versions check every clause.

```agda
choose : {A : Set} → (A → Bool → Bool) → A → List Bool
choose f x = f x true ∷ []
test1 : List Bool
test1 = choose {A = Bool} (λ { x false → x ; x true → false }) true
```

Each fresh process checks twelve copies of the same file argument with
`agx check --jobs 1 --safe`. Compare all twelve 129-definition summaries
byte for byte. Use `/usr/bin/time -lp` after one warm-up per build, then
alternate order across [nine pairs](control.csv).

| Build | Wall seconds | User seconds | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| Before | 0.03 | 0.02 | 20,545,536 | 317,779,661 |
| After | 0.03 | 0.02 | 20,545,536 | 319,386,034 |

Time and peak RSS medians were unchanged. Instructions increased
0.51% on this workload dominated by the new case.
