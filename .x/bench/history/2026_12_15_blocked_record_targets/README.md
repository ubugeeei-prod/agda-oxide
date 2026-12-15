# Blocked record targets in PLFA

The [previous 3,389 modules](../2026_12_15_empty_eta_splits/current.txt),
[Soundness](../2026_12_15_terminal_rewrite_capture/additions.txt), and
[BigStep](additions.txt) give a lower bound of 3,391 of 9,424 modules
across 47 additional projects. Union the three path lists with
`LC_ALL=C sort -u` to reproduce the count.

[PLFA `e5cf3cfc`](https://github.com/plfa/plfa.github.io/tree/e5cf3cfc81b95c09e3a648aee5012722ad80f116)
goes from 23 of 26 to **24 of 26**. The reference baseline `373a968ef`
stops in `part2/BigStep` at 294:40. Agda 2.8.0 accepts the original
with `--no-libraries --double-check`. All four Ag2O modes check its
35 definitions and the 23 modules the baseline accepted. The remaining
`part3/Adequacy` error at 585:14 is an unresolved implicit argument
that also blocks `part3/ContextualEquivalence`.

Run each module in its own process with default work limits. Set `P`
to PLFA's `src`, `S` to agda-stdlib `2a5a0dec`'s `src`, and `FILE` to
a module in `P`. Use `reference`, `cached`, `projection`, or `native`
for `MODE`.

```sh
ag2o check --jobs 1 --diagnostics compact --eval-mode "$MODE" \
  --include "$P" --include "$S" "$FILE"
agda --no-libraries --double-check -i "$P" -i "$S" "$FILE"
```

## Common checks

Compare the change on `373a968ef` with the exact baseline, using the
pinned OxCaml compiler and `/usr/bin/time -lp` on Apple silicon. Warm
both executables once. Use the reference command above, replacing `P`
with agda-categories `02be9337`'s `src` for Grothendieck. Both builds
report byte-for-byte identical results for all 118 definitions in
PLFA `part3/Denotational.lagda.md` and all 1,128 in
`Categories/Category/Construction/Grothendieck.agda`.

| Workload | Build | Elapsed s | User s | Maximum RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Denotational | Before | 1.53 | 0.60 | 107315200 | 3896957660 |
| Denotational | After | 1.49 | 0.57 | 107298816 | 3880885458 |
| Denotational | After | 1.76 | 0.58 | 107233280 | 3888208336 |
| Denotational | Before | 1.75 | 0.61 | 107429888 | 3870419579 |
| Grothendieck | Before | 12.05 | 7.19 | 863125504 | 62228674264 |
| Grothendieck | After | 9.53 | 7.04 | 862863360 | 62144702531 |
| Grothendieck | After | 7.48 | 6.63 | 863535104 | 62178937898 |
| Grothendieck | Before | 5.56 | 5.35 | 863125504 | 62088073770 |

Mean retired instructions rose 0.02% for Denotational and less than
0.01% for Grothendieck. Peak RSS fell 0.12% and rose 0.05%,
respectively. The elapsed samples include concurrent native
verification.
