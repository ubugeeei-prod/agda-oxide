# Inverse laws in agda-categories

[Decision 1382](../../../decisions/1382_singleton_laws.md) adds
`Categories/Multi/Category/Indexed.agda` to the
[previous 457 files](../2026_12_13_ag2o_replay/categories.txt). This gives
**458 of 502 files (91.24%)** cumulatively. No file in the pinned checkout
imports the new module. This run checked the new file only.

On Apple Silicon with OxCaml 5.4.0+ox use agda-categories `02be9337` and
standard library `2a5a0dec` with default checker limits.

```sh
c=.x/fixtures/git/agda_categories/src
s=.x/fixtures/git/standard_library/src
/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact --eval-mode reference \
  --include "$c" --include "$s" "$c/Categories/Multi/Category/Indexed.agda"
```

The baseline stops at 30:54 in reference, cached, native and projection
modes. The candidate checks all 22 definitions in each mode in 0.25,
0.26, 0.24 and 0.28 seconds respectively.

For equal output, use a scratch copy with module name `_`. At line 29
give all three unit types the level `{t}`. Start line 30 with
`⊤×⊤↔⊤ {t} = mk↔ₛ′ {A = ⊤ {t} × ⊤ {t}} {B = ⊤ {t}}` and keep the
four explicit arguments. Run three alternating pairs in fresh processes
using the default evaluator. Both builds report 22 definitions.

| Build | Elapsed seconds | Maximum resident bytes |
| --- | --- | --- |
| Before | 0.25, 0.24, 0.22 | 49856512, 49790976, 49119232 |
| After | 0.26, 0.23, 0.24 | 49348608, 49430528, 49332224 |

For each of the [five reduced cases](../../../../agda-oxide/semantics/elab/expressions/heads_test.ml),
compare `agda --no-libraries --double-check` (2.8.0) with all four modes.
The candidate and Agda accept both projections of a pair of units, reject
Bool and the record without eta, and report the proof hole as unsolved.
The baseline rejects all five.
