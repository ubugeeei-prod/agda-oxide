# Remaining cart-cube checks

Use the [inventory](../2026_12_22_higher_order_rewriting/README.md)
at `cb07a26f3` and the release checker at `a32afaeba`. The intervening
inventory commit changes no implementation. The [table](results.tsv)
lists every file missing from the 63-file cart-cube inventory, exit
codes and first errors. Diagnostic paths are relative to the fixture.

Check a Git export of `f80af5cf6638c85ffda2397a8e097b3e9decac1b`
with Agda 2.8.0. Check Kan and universe.LibFlat before the table run.
Reuse dependency interfaces in the export. Compare each root with
the checkout byte for byte before running the upstream command.

```sh
rtk proxy agda --no-libraries --rewriting -i agda "$root"
```

From the repository root, run release ag2o once per file and mode
with `reference`, `cached`, `native` and `projection`. The four runs
per root produced identical combined output and exit status.

```sh
dir=.x/fixtures/git/cart_cube
rtk proxy ag2o check --rewriting --jobs 1 --eval-mode "$mode" \
  --diagnostics compact --include "$dir/agda" "$dir/$root"
```

## Upper bound with unchanged inputs

Three disjoint sets already prevent full coverage under these pins.

| Evidence | Roots excluded from success |
| --- | ---: |
| [HoTT-Intro W-types and its importers](../2026_12_22_hott_intro_w_types/README.md) | 67 |
| [CS410-17 roots rejected by Agda](../2026_12_22_cs410_17_remaining/results.tsv) | 11 |
| [cart-cube roots rejected by Agda](results.tsv) | 59 |
| Total | 137 |

This leaves at most **12,206 of 12,343 (98.89%)**. Count only the
CS410-17 rows with upstream exit 42 here. Other failures could lower
the bound. All 137 files remain in the denominator, as recorded in
the [coverage decision](../../../decisions/3571_cart_cube_remaining.md).
