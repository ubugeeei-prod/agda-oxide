# Reversed composition walls

## Cubical Mini

Use package `fba95bc9622375fa5920851f13e7492f1adaf36e` and
`src/Foundations/Path/Groupoid.agda` with its original library options.
Agda 2.8.0 accepted the file with `--no-default-libraries`. The
[previous check](../2026_12_16_pending_path_equations/README.md) stopped
at 47:63. With reversed face comparison all four modes produced
identical stdout and checked 23 definitions.

```sh
/usr/bin/time -lp "$EXE" check --jobs 1 --diagnostics compact \
  --eval-mode "$MODE" --include src src/Foundations/Path/Groupoid.agda
```

| Mode | Wall s | Peak RSS bytes | Instructions retired |
| --- | ---: | ---: | ---: |
| Reference | 0.24 | 39337984 | 2274763747 |
| Cached | 0.24 | 39288832 | 2269933109 |
| Native | 0.24 | 39370752 | 2268699017 |
| Projection | 0.24 | 39223296 | 2276003095 |

## Equal-output checks

Use the previous check's pinned compiler, machine and one-job reference
command in fresh processes. Compare 1753de64 with the pending equation
retry (A) to the same build with reversed walls (B) in A, B, B, A
order. Repeat the previous 64-file workload. For the second workload
copy the full original to `src/GDirect.agda`, rename its module to
`GDirect` and replace both uses of `sym` on line 47 with `symₚ`.
Agda accepted this control, SHA-256
`c857f1f962887aeca5e168fe81e4e85b4329e06af5df605fcee337e1199777d8`.
Both workloads had identical stdout across builds.

| Inputs | Build | Wall s | Peak RSS bytes | Instructions retired |
| --- | --- | ---: | ---: | ---: |
| 64 verified files | A | 1.55, 1.52 | 91799552, 91750400 | 14649793055, 14636626742 |
| 64 verified files | B | 1.55, 1.55 | 91815936, 91783168 | 14648322055, 14650059817 |
| GDirect | A | 0.24, 0.23 | 39387136, 39321600 | 2264855163, 2262741560 |
| GDirect | B | 0.23, 0.23 | 39190528, 39190528 | 2257965310, 2258923096 |

Mean instructions changed by +0.04% and −0.24%, respectively.
Peak RSS rose by 16384 bytes on the 64 files. The applied-carrier
unit test still requires the same step cost as plain spine comparison.

## Controls

Compare the walls `p (j ∧ (i ∨ ~ i))` and `p j` on opposite orderings
of the boundary, both in a path equality and inside a family over
lines. Replace the first wall's factor by only `i` or only `~ i`,
or change the second extent to a meet. Both positives and all six
negatives agreed with Agda `--no-libraries --double-check` in every
mode. The unit tests also change the base, carrier and face variable.

Lint and the native unification (259), meta (111), instance (115)
and elaboration (136) cases passed with the level and interval
differentials. Agda double-checked the wall model and Ag2O checked
its 17 definitions in reference mode.
