# Empty eta-record splits in PLFA

The [previous 3,384](../2026_12_15_record_bottom_sort/current.txt) plus
[five additions](additions.txt) give [3,389 of 9,424](current.txt)
checked modules across 47 additional projects. The additions are
independent of Cubical. The single-version totals are 3,336 for v0.9,
3,339 for 2d159b4d and 3,387 for f92da774.

[PLFA](https://github.com/plfa/plfa.github.io/tree/e5cf3cfc81b95c09e3a648aee5012722ad80f116)
reaches **22 of 26** checked modules. With `0f95eef82`, all nine
outstanding paths stopped at the implicit witness in `Untyped` at
357:69. Agda 2.8.0 with `--double-check` accepted all nine originals.
[Decision 1485](../../../decisions/1485_empty_eta_split_polarity.md)
explains the comparison that now settles the witness.

Run each file in its own process with default work limits. Set `P` to
the `src` directory of the pinned PLFA export, `S` to the `src`
directory of standard library `2a5a0dec`, and `FILE` to a path in `P`.

```sh
ag2o check --jobs 1 --diagnostics compact --eval-mode "$MODE" \
  --include "$P" --include "$S" "$FILE"
agda --no-libraries --double-check -i "$P" -i "$S" "$FILE"
```

All four evaluation modes reported the following counts.

| Module | Checked definitions |
| --- | ---: |
| `part2/Confluence` | 37 |
| `part2/Substitution` | 64 |
| `part2/Untyped` | 72 |
| `part3/Compositional` | 34 |
| `part3/Denotational` | 118 |

`BigStep` still fails at 294:40 on a polymorphic substitution. It
blocks the imports of `Adequacy` and `ContextualEquivalence`.
`Soundness` fails at 398:62 on conversion of a with-expression.

## Common checks

Run PLFA `part2/DeBruijn.lagda.md` and agda-categories
`Categories/Category/Construction/Grothendieck.agda` in reference mode
under `/usr/bin/time -lp` on Apple silicon with the pinned OxCaml
toolchain. Use agda-categories `02be9337` and the same standard library
pin. Each pair compares `0f95eef82` with the change on that base.
Outputs match byte for byte for all 91 definitions in DeBruijn and
all 1,128 definitions in Grothendieck.

| Workload | Build | Elapsed s | User s | Maximum RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| DeBruijn | Before | 0.35 | 0.31 | 99549184 | 3465511292 |
| DeBruijn | After | 0.34 | 0.31 | 99532800 | 3451269726 |
| DeBruijn | After | 0.34 | 0.30 | 99532800 | 3467453927 |
| DeBruijn | Before | 0.35 | 0.31 | 99598336 | 3469132139 |
| Grothendieck | Before | 4.96 | 4.74 | 862519296 | 62127665836 |
| Grothendieck | After | 4.83 | 4.66 | 862617600 | 62110230039 |
| Grothendieck | After | 4.88 | 4.72 | 862617600 | 62113728690 |
| Grothendieck | Before | 4.75 | 4.59 | 862584832 | 62091061702 |

Mean retired instructions fell 0.23% for DeBruijn and changed by less
than 0.01% for Grothendieck. Peak RSS changed by less than 0.1% for
each workload. The measurements include concurrent work.
