# Returned captures in PLFA rewrites

The [previous 3,389](../2026_12_15_empty_eta_splits/current.txt) and the
[newly checked module](additions.txt) give a lower bound of 3,390 of
9,424 modules across 47 additional projects. Union the two path lists
with `LC_ALL=C sort -u` to reproduce the count.

[PLFA `e5cf3cfc`](https://github.com/plfa/plfa.github.io/tree/e5cf3cfc81b95c09e3a648aee5012722ad80f116)
goes from 22 of 26 to **23 of 26**. The reference baseline stopped in
`part3/Soundness` at 398:62. Agda 2.8.0 accepts the original with
`--no-libraries --double-check`. All four Ag2O evaluation modes now
check its 67 definitions and the original 22 passing modules.
`part2/BigStep` still stops at 294:40 and blocks `part3/Adequacy` and
`part3/ContextualEquivalence`.

Run each module in its own process with default work limits. Set `P` to
PLFA's `src`, `S` to agda-stdlib `2a5a0dec`'s `src`, and `FILE` to
a module in `P`. Use `reference`, `cached`, `projection`, or `native`
for `MODE`.

```sh
ag2o check --jobs 1 --diagnostics compact --eval-mode "$MODE" \
  --include "$P" --include "$S" "$FILE"
agda --no-libraries --double-check -i "$P" -i "$S" "$FILE"
```

Both Agda 2.8.0 and all four Ag2O modes accept the original
`web/playground/examples/12_concurrency_and_resources/permission_calculus.agda`
and `lib/agda/editor/editor/units.agda`. With Node 24.22.2, the original
permission-calculus conformance snapshot still records seven values
agreeing in JavaScript and Wasm, with zero traps. The editor generator
and a UTF-16 line-position check also pass. [Decision
1502](../../../decisions/1502_terminal_rewrite_capture.md) gives the
regression controls for the rewrite itself.

## Common checks

Compare the rewrite change on `8e1cf13ce` with that exact baseline,
using pinned OxCaml on Apple silicon. Run the reference command above
under `/usr/bin/time -lp`, warming each executable once. For
Grothendieck, replace `P` with agda-categories `02be9337`'s `src`.
Both builds report byte-for-byte identical results for all 118
definitions in PLFA `part3/Denotational.lagda.md` and all 1,128 in
`Categories/Category/Construction/Grothendieck.agda`.

| Workload | Build | Elapsed s | User s | Maximum RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Denotational | Before | 0.36 | 0.33 | 107315200 | 3817034833 |
| Denotational | After | 0.38 | 0.34 | 107331584 | 3838765283 |
| Denotational | After | 0.39 | 0.34 | 107315200 | 3836644650 |
| Denotational | Before | 0.38 | 0.34 | 107380736 | 3840994328 |
| Grothendieck | Before | 4.85 | 4.62 | 863289344 | 62006583513 |
| Grothendieck | After | 5.10 | 4.72 | 862830592 | 62064264420 |
| Grothendieck | After | 4.95 | 4.75 | 862912512 | 62043686538 |
| Grothendieck | Before | 5.35 | 5.06 | 862961664 | 62140358497 |

Mean retired instructions rose 0.23% for Denotational and fell 0.03%
for Grothendieck. Maximum RSS changed by less than 0.05% for each
workload. The measurements include concurrent work.
