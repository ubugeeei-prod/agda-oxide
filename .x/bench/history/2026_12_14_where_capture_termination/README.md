# Captures in where-helper termination

[Decision 1357](../../../decisions/1357_where_capture_termination.md)

The [owned rejection](../../../fixtures/owned/features/ch26_termination_checking/ex40_reject_helper_through_alias.agda)
now fails during termination checking. Agda 2.8.0 also rejects a
recursive call on a captured `whole@(suc n)` or on an explicit
`suc n`. A call on the captured `n` checks. The call on `whole`
checks with `--termination-depth=2`.

## Equal-output controls

Compare the development build at `70b50fc7` with the changed build,
using OxCaml 5.4.0+ox on macOS arm64. Run `ag2o check --jobs 1
--diagnostics compact` on the following controls.

- Repeat the depth-two termination regression 32 times in one file.
  Give the outer functions distinct names and keep the `where` helper
  local to its clause. Both binaries checked 64 definitions.
- Check `Data.Nat.Properties` and `Function.Bundles` together with
  the pinned standard-library `src` directory as the include root.
  Both binaries checked 2,099 and 1,021 definitions, respectively.

The [12 measured pairs for each control](samples.csv) had identical
stdout. One warmup pair was discarded per control. Measurements ran
alongside the native tests.

| Control | Build | Median wall seconds | Median peak RSS bytes | Median retired instructions |
| --- | --- | ---: | ---: | ---: |
| Where helper | Baseline | <0.01 | 13,484,032 | 58,679,461.5 |
| Where helper | Changed | <0.01 | 13,615,104 | 58,697,112.5 |
| Standard library | Baseline | 0.330 | 99,753,984 | 3,842,536,269.5 |
| Standard library | Changed | 0.345 | 99,794,944 | 3,842,533,187.5 |

Median retired instructions were within 0.04% of the baseline on both
controls.
