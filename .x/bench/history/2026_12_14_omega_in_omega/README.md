# Omega-in-omega conversion

[Decision 1360](../../../decisions/1360_omega_in_omega.md)

The two owned `--omega-in-omega` cases and Agda's
`test/Succeed/OmegaInOmega.agda` exercise both the new conversion and
the existing finite universe checks.

Compare development builds at `51d16533` and with the change, on macOS
arm64 with OxCaml 5.4.0+ox. Run `ag2o check --jobs 1 --diagnostics compact`
on `Data.Nat.Properties` and `Function.Bundles` in one invocation with
the pinned standard-library `src` directory as the include root.

The [13 measured pairs](samples.csv), after one warmup pair, produced
identical stdout. Each build checked 2,099 and 1,021 definitions.

| Build | Median wall seconds | Median peak RSS bytes | Median retired instructions |
| --- | ---: | ---: | ---: |
| Baseline | 0.42 | 100,204,544 | 3,885,123,648 |
| Changed | 0.43 | 100,220,928 | 3,881,029,387 |

Median retired instructions were within 0.11% of the baseline.
