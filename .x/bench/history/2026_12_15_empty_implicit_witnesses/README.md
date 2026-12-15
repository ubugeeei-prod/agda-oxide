# Empty implicit witnesses in PLFA

The [previous 3,391 modules](../2026_12_15_blocked_record_targets/README.md)
and the [two additions](additions.txt) give a lower bound of 3,393 of
9,424 modules across 47 additional projects. Add these paths to the
previous union before running `LC_ALL=C sort -u`.

[PLFA `e5cf3cfc`](https://github.com/plfa/plfa.github.io/tree/e5cf3cfc81b95c09e3a648aee5012722ad80f116)
goes from 24 of 26 to **26 of 26**. The baseline stops at
`plfa/part3/Adequacy.lagda.md:585:14` on an unresolved implicit argument.
That failure also blocks `plfa/part3/ContextualEquivalence.lagda.md`.
Agda 2.8.0 accepts the original modules with
`--no-libraries --double-check`. All four Ag2O modes check all 26
modules, including 71 definitions in `Adequacy` and 7 definitions in
`ContextualEquivalence`.

Set `P` to PLFA's `src`, `S` to agda-stdlib `2a5a0dec`'s `src`, and
`FILE` to the full path of a module. Run each module in its own process
with default work limits and use `reference`, `cached`, `projection`,
and `native` for `MODE`.

```sh
ag2o check --jobs 1 --diagnostics compact --eval-mode "$MODE" \
  --include "$P" --include "$S" "$FILE"
agda --no-libraries --double-check -i "$P" -i "$S" "$FILE"
```

The [focused checks](../../../../agda-oxide/semantics/elab/expressions/expression_test.ml)
cover a bare proof, parentheses, a known environment argument, an
indexed empty domain with a subsequent argument, underdetermined and
incompatible environments, and a subsequent operand that provides no
information about the environments.

## Common checks

Compare the change on `fc541fb85` with that exact baseline using the
pinned OxCaml compiler and `/usr/bin/time -lp` on Apple silicon. Warm
both builds once. Use the reference command above, substituting
agda-categories `02be9337`'s `src` for Grothendieck. The two builds
give byte-for-byte identical output for the 118 definitions in
`plfa/part3/Denotational.lagda.md` and the 1,128 definitions in
`Categories/Category/Construction/Grothendieck.agda`.

| Workload | Build | Elapsed s | User s | Maximum RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Denotational | Before | 0.40 | 0.37 | 107233280 | 3835841990 |
| Denotational | After | 0.44 | 0.39 | 107266048 | 3825353456 |
| Denotational | After | 0.48 | 0.42 | 107331584 | 3828189351 |
| Denotational | Before | 0.46 | 0.41 | 108052480 | 3836938047 |
| Grothendieck | Before | 8.16 | 7.13 | 867336192 | 62161418413 |
| Grothendieck | After | 13.38 | 7.62 | 862748672 | 62189252429 |
| Grothendieck | After | 24.59 | 7.63 | 855425024 | 62266121941 |
| Grothendieck | Before | 18.64 | 7.45 | 862879744 | 62243680120 |

Average retired instructions fell by 0.25% on Denotational and
rose by 0.04% on Grothendieck. The elapsed samples varied with
concurrent native verification.
