# Dotted field operands in PS-Lenses

The [previous 3,393 modules](../2026_12_15_empty_implicit_witnesses/README.md)
and [13 additions](additions.txt) give a lower bound of 3,406 of 9,424
modules across 47 additional projects. Add these paths to the previous
union before running `LC_ALL=C sort -u`.

[PS-Lenses `c528a6b8`](https://github.com/kztk-m/ps-lenses-agda/tree/c528a6b831fea76ce684368b7e22eb4e81961a27)
goes from 7 of 23 to **20 of 23** in all four Ag2O modes. The baseline
reports that `Carrier` is not a field of `Poset₀` at
`Domain.agda:367:19`. Agda 2.8.0 accepts the original `Domain.agda`
and the [reduced projection cases](../../../../agda-oxide/semantics/elab/clauses/copatterns_test.ml).

Set `L` to the pinned PS-Lenses directory, `S` to agda-stdlib
`2a5a0dec`'s `src`, and `FILE` to one of the 23 tracked Agda files.
Run each module separately with default limits. Use `reference`,
`cached`, `projection`, and `native` for `MODE`.

```sh
ag2o check --jobs 1 --diagnostics compact --eval-mode "$MODE" \
  --include "$L" --include "$S" "$FILE"
agda --no-libraries --double-check -WnoUnsupportedIndexedMatch \
  -i "$L" -i "$S" "$FILE"
```

`Domain/QList.agda:31:20` still fails on a wildcard match.
`FilterExample.agda:466:18` still fails to disambiguate the projection
`A-req`. That failure also blocks `Main.agda`.

## Common checks

Use the reference command above with the pinned OxCaml compiler on
Apple silicon at baseline `7cd18aa94` and with this change. Warm both
builds once, then use `/usr/bin/time -lp` in before, after, after,
before order. For Grothendieck use agda-categories `02be9337`'s
`src` as `L`. Both builds report byte-for-byte identical output for
the 277 definitions in PS-Lenses `PosetProperties.agda` and the
1,128 definitions in `Categories/Category/Construction/Grothendieck.agda`.

| Workload | Build | Elapsed s | User s | Maximum RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| PosetProperties | Before | 0.19 | 0.15 | 44646400 | 1195970705 |
| PosetProperties | After | 0.19 | 0.15 | 44695552 | 1189264029 |
| PosetProperties | After | 0.17 | 0.14 | 44679168 | 1186854703 |
| PosetProperties | Before | 0.16 | 0.13 | 44597248 | 1179580535 |
| Grothendieck | Before | 11.18 | 7.96 | 862928896 | 62452946471 |
| Grothendieck | After | 9.26 | 7.60 | 863846400 | 62277040620 |
| Grothendieck | After | 9.52 | 7.67 | 863010816 | 62375616611 |
| Grothendieck | Before | 11.39 | 7.41 | 862912512 | 62246920347 |

Mean retired instructions increased 0.02% for PosetProperties and
decreased 0.04% for Grothendieck. Peak RSS differed by less than 0.2%
for both workloads. The elapsed samples include concurrent verification.
