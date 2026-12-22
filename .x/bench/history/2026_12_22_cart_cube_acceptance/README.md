# cart-cube coverage with both option sets

| Measure | Checked | Rate |
| --- | ---: | ---: |
| All pinned files | 4 / 63 | 6.35% |
| Files accepted by Agda 2.8.0 | 4 / 4 | 100% |

Of the 59 rejected roots, 56 fail on instance search with the manifest
flags and on an import requiring rewriting without them. Two have
parse errors and one has a misplaced hidden argument. The [table](results.tsv)
also shows why Interval and Cofibs stay in the goal. They need the
manifest flag. Only Lib and Prop pass both ways.

Use separate exports of the tracked agda directory at
`f80af5cf6638c85ffda2397a8e097b3e9decac1b`. Compare each input to
the checkout. Reuse dependency interfaces within each export. The
manifest column combines the [59 previous failures](../2026_12_22_cart_cube_remaining/results.tsv)
and four fresh successes with the first command. Run the second
on all 63. The pin contains no .agda-lib file.

```sh
rtk proxy agda --no-libraries --rewriting -i agda "$root"
rtk proxy agda --no-libraries -i agda "$root"
```

Run the four passing paths together at `63b6ee1a1`, in table order,
for reference, cached, native and projection. Each mode checked
132 definitions. Warning and success lines interleaved differently
with combined output. A second pass gave identical stdout and
identical stderr across all modes when captured separately.

```sh
rtk proxy ag2o check --rewriting --jobs 1 --eval-mode "$mode" \
  --diagnostics compact --include .x/fixtures/git/cart_cube/agda "$@"
```
