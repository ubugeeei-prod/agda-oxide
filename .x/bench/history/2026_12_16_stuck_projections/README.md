# Inference through blocked projections

[Decision 2276](../../../decisions/2276_stuck_projections.md) reaches the
next inference problem in Cubical/Algebra/Group/ZAction.agda at
f92da774dd687f717fd0db4e095768e1b73c7a8f. At 140 million steps it gets
past line 244 and fails at line 607. At the default limit the checker
exhausts its budget. Neither run counts toward coverage.

## Controls

Compare the release checker from [2274](../2026_12_16_expression_calls/README.md)
(`scoped`, before the concurrent unreachable with-clause edit) with
`zblock` (98dfe9d6f plus 2276). The intervening clause change is present
only in the latter. Both use OxCaml 5.4.0+ox on a shared M5 Pro. Use
the [ABBA protocol](../2026_12_16_group_path/README.md) at the default
limits and compare mean values of two fresh processes per build.
All [12 reports](runs.tsv) matched byte for byte per input.

| Input | Instructions | Peak RSS | User CPU | Wall |
| --- | ---: | ---: | ---: | ---: |
| ZBound | −0.06% | +0.17% | −3.53% | −15.21% |
| mod (IntMod) | +0.07% | +1.17% | −1.98% | −10.22% |
| full (GroupPath) | −0.02% | −0.04% | −4.52% | −5.02% |

Wall times reflect substantial contention. Even the two baseline IntMod
runs ranged from 13.71 to 28.96 seconds. Peak RSS increased on IntMod.
These samples do not establish a speedup.

To reconstruct ZBound, take lines 4–5, 7, 14–18 and 242–255 of ZAction.
Set the module name to ZBound and add the library options
`--safe --cubical --no-import-sorts --guardedness`. Remove the two spaces
of outer indentation from the last block. Supply `n (intLem₁ n m .fst)`
for both pairs of holes in `lem _ _`. Include the containing directory
and the Cubical root. Agda 2.8.0 also checks the original inferred form
(Zed). All four local modes check Zed after the change. Previously its
first pair of holes remained unsolved.
