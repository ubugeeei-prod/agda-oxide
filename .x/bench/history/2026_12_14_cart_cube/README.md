# Additional project coverage with cart-cube

[Decision 1260](../../../decisions/1260_rewriting_defaults.md) · [Checked paths](current.txt)

The [previous inventory](../2026_12_14_old_builtins/current.txt) had
2,902 distinct paths. Union it with the additions below and sort by
byte order. The cumulative lower bound is **2,928 of 9,424** (31.07%)
across 47 projects.

| Project | Added | Checked |
| --- | ---: | ---: |
| [logrel-mltt](../2026_12_14_polarity_saturation/README.md) | [21](../2026_12_14_polarity_saturation/additions.txt) | 85 / 94 |
| [agda-prelude](../2026_12_14_shared_signature/README.md) | [1](../2026_12_14_shared_signature/additions.txt) | 77 / 139 |
| [cart-cube](https://github.com/dlicata335/cart-cube/tree/f80af5cf6638c85ffda2397a8e097b3e9decac1b) | [4](additions.txt) | 4 / 63 |

## Rewriting

Set `ROOT=.x/fixtures/git/cart_cube/agda`. Check each original file with
`ag2o check --jobs 1 --diagnostics compact --rewriting --include "$ROOT" "$FILE"`.
Cofibs (25 definitions), Interval (10), Lib (85) and Prop (12) also
produce identical results and warnings as a batch in reference, cached,
native and projection modes. The warnings concern explicit arguments
to instances at Cofibs lines 42 and 48 and an obsolete REFL builtin at
Lib line 23. Lib and Prop already checked without the new flag but were
absent from the previous inventory.

Agda 2.8.0 accepted all four with
`agda --no-libraries -i . --rewriting --double-check FILE` in a fresh copy
with a local library named cart-cube, include directory `.` and flag
`--rewriting`. Both checkers fail to find an instance in Kan at 149:40.
That error blocks 56 of Ag2O's 63 attempts. UCov and universe still fail
to parse and LibFlat reports an unexpected hidden argument.

## Equal-output control

In one process repeat the path `"$ROOT/Lib.agda"` 64 times after
`ag2o check --jobs 1 --diagnostics compact --include "$ROOT"`.
Add `--rewriting` to the enabled configuration. Compare the polarity
candidate with the build adding shared signatures and the CLI option.
The input has no shared nonterminating signature. Output and warnings
matched. Discard warmup runs and rotate invocation order over six
[triples](pairs.csv) measured with `/usr/bin/time -lp` on Darwin arm64.

| Median | Wall seconds | User seconds | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| Before | 0.685 | 0.545 | 24,608,768 | 4,296,682,579.5 |
| Default | 0.700 | 0.540 | 24,879,104 | 4,298,443,782 |
| Enabled | 0.685 | 0.545 | 24,846,336 | 4,298,134,661.5 |

Default median peak RSS grew by 264 KiB and median wall time by 15 ms.
