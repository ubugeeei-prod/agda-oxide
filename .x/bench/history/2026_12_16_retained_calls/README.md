# Retained lossy calls across one declaration

[Decision 2331](../../../decisions/2331_retained_calls.md) compares base
with cand (the same tree plus the retained-call table). All runs are
release builds on the Blacksmith Testbox (32 vCPU Linux) with Cubical
f92da774dd687f717fd0db4e095768e1b73c7a8f, run from its root with
`check --jobs 1 --diagnostics compact --include .` unless stated.

## Steps per declaration in Ring.Properties

Base is 91dbc2aa5. Steps come from a debug-only line that printed the
budget spent by each top-level declaration, applied to both builds with
`--max-steps 2000000000`. A second debug counter recorded each
evaluation of `uaRing` that cost at least one million steps.

| Line | Declaration | Base | Cand |
| ---: | --- | ---: | ---: |
| 302 | `uaCompRingEquiv` | 87,563,522 | 14,779,178 |
| 318 | `recPT→Ring` | 36,582,333 | 18,711,552 |
| — | `uaRing` evaluations ≥ 1M steps | 85 | 24 |

Base exhausted the default budget; cand checked all 194 definitions at
the default limit in 12.0 s and 1.08 GB.

## Current main

Base is 882e4f76f, which already includes [2305](../../../decisions/2305_resumed_spines.md).

| Input | Build | Wall | Peak RSS | Result |
| --- | --- | ---: | ---: | --- |
| Ring.Properties | base | 14.93 s | 1,542,340 KB | 194 definitions |
| Ring.Properties | cand | 10.04 s | 1,038,892 KB | 194 definitions |
| 889 accepted modules, `--jobs 32` | base | 587.3 s | 38.1 GB | all checked |
| 889 accepted modules, `--jobs 32` | cand | 532.0 s | 36.3 GB | all checked |

The 889 modules are the
[algebra actions list](../2026_12_16_cubical_algebra_actions/checked.txt).
Standard output was byte-identical. On the earlier 861-module
[chain complex list](../2026_12_16_chain_complex/checked.txt) at
91dbc2aa5 the outputs were also identical, with 316.4 s and 33.9 GB for
base and 307.4 s and 36.7 GB for cand. Single runs under one process do
not establish a speedup, and peak memory of the whole run moved both ways.

## Dependents

Each of the 259 modules whose import closure contains Ring.Properties was
checked by cand in its own process with the default limit and a 600 s
timeout: 56 checked, 130 failed with a typing error and 73 exhausted a
resource. Thirty of the 56 were not in the accepted list. Base checked 20
of those 30 as well. The [ten others](dependents_new.txt) exhaust base's
budget in an import: Ring.Properties at line 320 (`recPT→Ring`) or
CommRing.Properties at line 384, its commutative counterpart. They have not
yet been checked with Agda 2.8.0 for a coverage record. The first failing
module, by number of dependents blocked:

| Module and line | Kind | Dependents |
| --- | --- | ---: |
| CommRing/Ideal/Base.agda:84 | typing | 38 |
| Data/Int/Divisibility.agda:86 | typing | 35 |
| AbGroup/TensorProduct.agda:361 | resource | 31 |
| GradedRing/Base.agda:44 | typing | 16 |
| CommRing/Localisation/Base.agda:116 | resource | 12 |
| CommAlgebra/AsModule/Properties.agda:279 | resource | 11 |
| CommRing/Instances/Unit.agda:37 | typing | 9 |
| CommAlgebra/Univalence.agda:40 | resource | 7 |
