# Suspension maps and interval constructors

[Decision 2136](../../../decisions/2136_suspension_edge.md)

## Original Cubical file

Use Cubical `f92da774dd687f717fd0db4e095768e1b73c7a8f`.
The SHA-256 digest of `Cubical/HITs/Sn/Multiplication.agda` was
`6bdbebc5e1aa42a4a855a04d4d3fb1a95e0d591af04cd375a2b1416993028c9d`.
Agda 2.8.0 checked the file in a scratch copy with its own interface
removed and imported interfaces available. The command was
`agda --no-default-libraries Cubical/HITs/Sn/Multiplication.agda`.

Ag2O at `5be1a331` rejected the boundary at 157:5. At `31e393ae`
all four modes checked 113 definitions at the default resource budgets.
Each row came from one fresh process built with OxCaml 5.4.0+ox.

```sh
/usr/bin/time -lp ag2o check --jobs 1 --eval-mode "$mode" --diagnostics compact \
  --include "$root" "$root/Cubical/HITs/Sn/Multiplication.agda"
```

| Mode | Wall s | User s | Peak RSS bytes |
| --- | ---: | ---: | ---: |
| reference | 10.25 | 10.14 | 659456000 |
| cached | 10.31 | 10.19 | 674594816 |
| native | 10.27 | 10.13 | 673677312 |
| projection | 10.30 | 10.17 | 656097280 |

## Controls

For each [source](../../../../agda-oxide/semantics/elab/driver/elab_composition_and_split_test.ml)
in the fixed endpoint and second split tests, include
`{-# OPTIONS --safe --cubical #-}` and a matching module declaration.
Run `agda --double-check --no-libraries` and the four CLI modes on each
file. The forward and reversed transports and the heterogeneous map
passed. Dropping the walls, reversing the expected orientation,
changing the payload, substituting an independent extent and omitting
the mapped transport all failed. Agda reported `UnequalTerms` and
Ag2O rejected each at endpoint `i1`. The baseline rejected all eight.

Native evaluator, unifier and elaborator tests passed 143, 254 and
130 cases respectively. The interval differential passed too.

## Equal results

Use the second split source through the definition of `left`, import
`i0` as well and set the module name to `cost_edges`. Add this definition
and repeat the four lines after it with `N` ranging from 0 through 159.

```agda
  moved = primTransp (λ _ → D A) i0 (edge x i)
  mapN : observe (act f (primHComp {φ = i} (λ j _ → edge x j) l)) ≡ left
  mapN _ = left
  moveN : primTransp (λ _ → D A) i0 (edge x i) ≡ moved
  moveN _ = moved
```

Each fresh process ran
`/usr/bin/time -lp ag2o check --jobs 1 --eval-mode reference --diagnostics compact cost_edges.agda`
and printed the same 331-definition result.

| Revision | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| 5be1a331 | 0.02 | 0.02 | 22495232 | 214258654 |
| 31e393ae | 0.03 | 0.02 | 22347776 | 251379525 |
| 31e393ae | 0.03 | 0.02 | 22347776 | 251427216 |
| 5be1a331 | 0.02 | 0.02 | 22478848 | 214006189 |

This workload repeatedly forces both reductions where the old evaluator
could compare stuck terms. Mean retired instructions grew 17.41% and
mean peak RSS fell 0.62%. The wall time difference equals the timer's
0.01 s reporting precision.

Run the original module command above with `mode=reference` and
`Cubical/HITs/Susp/Properties.agda` instead. Both revisions checked
81 definitions every time.

| Revision | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| 5be1a331 | 7.40 | 7.29 | 467271680 | 73018541304 |
| 31e393ae | 7.42 | 7.31 | 465846272 | 73008991161 |
| 31e393ae | 7.38 | 7.28 | 465043456 | 72994997249 |
| 5be1a331 | 7.55 | 7.43 | 466190336 | 73003913239 |

On this file, mean retired instructions differed by less than 0.02%
and mean peak RSS fell 0.28%. Two observations per build are too few
to infer a speedup.

## Upstream Cubical coverage

The [previous 820](../2026_12_16_cubical_roots/checked.txt) and
[the new paths](additions.txt) bring the [cumulative list](checked.txt)
to **821/1,257** (65.31%). The combined build at e4e18bcb includes
the implementation from 38a0a7d9. Both direct dependents Group/Join
and Whitehead still exceed the default resource budget.
See the [integrated runs](integration.tsv) for all four modes.
