# Replaying graded erasure and overloaded transport

The [constructor retry change](../../../decisions/2561_constructor_retry.md)
restores an existing success. Both [paths](checks.txt) already occur
in the [ledger](../2026_12_19_applied_families/current.txt).

## Regression

On the original graded-type-theory export at `fbe73619ae020bee2ca5caabf97903d1eef5df7d`,
Agda 2.8.0 accepted `Definition/Untyped/Erased.agda` with the
[two pinned libraries](../2026_12_15_substitution_conversion/README.md#original-sources)
and an 8 GiB heap limit. Its SHA-256 matched the fixture
(`8684af5c576a24e0820144e678e5c732b76fb2e3f67b820a613b58c47d0a0f03`).

| Release builds tested | Reference result |
| --- | --- |
| efb7690a1, 500e32cf8, 223138308, ae8c02908 | 776 definitions |
| 0628fa3c2, 2d3b94cfc, 03ade9483, a506e10ca | Unsolved implicit argument at 251:115 |
| With the retry guard on 7bf9f51e9 | 776 definitions |

The [fresh processes](integration.tsv) used
`ag2o check --jobs 1 --eval-mode MODE --diagnostics compact --include ROOT
--include .x/fixtures/git/standard_library/src FILE` at default limits.
Use `.x/fixtures/git/graded_type_theory` for Erased and
`.x/fixtures/git/mech_type_theories/src` for Completeness.Pi.
All four evaluators agreed on each result.

## Common work

The [control runs](controls.tsv) compare a506e10ca with the guarded
build using the release profile of OxCaml 5.4.0+ox. The intervening
7bf9f51e9 moved the copy naming helper. The same reference commands
ran under `/usr/bin/time -lp` in base, candidate, candidate, base order
with identical output. Other checks ran concurrently.

| File | Mean user seconds, base → candidate | Mean peak RSS change | Mean instructions change |
| --- | ---: | ---: | ---: |
| Completeness.Pi | 5.630 → 5.625 | +0.02% | +0.01% |
| Untyped.Properties | 2.980 → 2.975 | +0.06% | −0.03% |

Two runs per build are insufficient to establish a speed change.
