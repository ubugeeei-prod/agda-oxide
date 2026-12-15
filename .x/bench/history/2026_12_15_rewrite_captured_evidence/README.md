# Captured evidence in PLFA rewrites

The [previous 3,389](../2026_12_15_empty_eta_splits/current.txt) and the
[newly checked module](additions.txt) give a lower bound of 3,390 of
9,424 modules across 47 additional projects. Union the two sorted path
lists with `LC_ALL=C sort -u` to reproduce the count.

[PLFA `e5cf3cfc`](https://github.com/plfa/plfa.github.io/tree/e5cf3cfc81b95c09e3a648aee5012722ad80f116)
goes from 22 of 26 to **23 of 26**. The reference baseline `463d3d42c`
stopped in `part3/Soundness` at 398:62. Agda 2.8.0 accepted the original
with `--no-libraries --double-check`. All four Ag2O evaluation modes
now check its 67 definitions. The other 22 passing modules passed in
every mode. `part2/BigStep` still stops at 294:40 and blocks
`part3/Adequacy` and `part3/ContextualEquivalence`.

Run each module in its own process with default work limits. Set `P` to
PLFA's `src`, `S` to agda-stdlib `2a5a0dec`'s `src`, and `FILE` to a
module in `P`. Use `reference`, `cached`, `projection`, or `native` for
`MODE`.

```sh
ag2o check --jobs 1 --diagnostics compact --eval-mode "$MODE" \
  --include "$P" --include "$S" "$FILE"
agda --no-libraries --double-check -i "$P" -i "$S" "$FILE"
```

## Common checks

Measure the reference command above with `/usr/bin/time -lp` on Apple
silicon with pinned OxCaml, alternating builds as shown. For
Grothendieck use the agda-categories `02be9337` source root in place of
`P`. Before and after outputs match byte for byte for all 118
definitions in PLFA `part3/Denotational.lagda.md` and all 1,128 in
`Categories/Category/Construction/Grothendieck.agda`.

| Workload | Build | Elapsed s | User s | Maximum RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Denotational | Before | 1.10 | 0.36 | 107347968 | 3861142761 |
| Denotational | After | 0.41 | 0.37 | 107266048 | 3829658862 |
| Denotational | After | 0.42 | 0.37 | 107708416 | 3850722808 |
| Denotational | Before | 0.38 | 0.34 | 107331584 | 3820380684 |
| Grothendieck | Before | 5.08 | 4.79 | 863027200 | 62095731702 |
| Grothendieck | After | 5.14 | 4.88 | 863764480 | 62093958889 |
| Grothendieck | After | 5.04 | 4.81 | 862879744 | 62067083584 |
| Grothendieck | Before | 5.05 | 4.80 | 862928896 | 62076125715 |

Mean retired instructions changed by less than 0.02% on both workloads.
Maximum RSS increased by 0.34% for Denotational and 0.09% for
Grothendieck. Denotational's first launch took 1.10 s elapsed despite
0.36 s of user CPU time. The remaining elapsed samples were 0.38–0.42 s.
