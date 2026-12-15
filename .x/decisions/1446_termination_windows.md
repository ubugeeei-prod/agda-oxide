# Sample completed application visits in windows

The [shared termination walk](1444_shared_termination.md) makes
FullReduction practical. A fresh-process replay at f5e04b16 showed
a regression on EqRelInstance. The checker exhausted the default
step budget. The last passing control was 8ac8bf28. Removing only
the call-preserving constructor assignment did not restore the check.
The shared traversal was doing a hash lookup on every application
after an initial 65,536 applications per walk.

Keep this initial scan. Then look up 32 consecutive applications in
each group of 1,024. Each lookup still costs a step. Outside the
window descend normally. Only a completed visit to the same object
in the same scope and guarding position can justify skipping work.
The table bounds and step limit are unchanged. Consecutive probes
let sibling terms share work. Spacing probes uniformly can repeatedly
miss that opportunity.

## Trials

The [replay](../bench/history/2026_12_15_package_replay/README.md#termination)
includes both default-budget checks. On top of 679c8480 the following
reference trials used the same pinned compiler and sources.

| Lookup policy | EqRelInstance | FullReduction | Shared tree test |
| --- | --- | --- | --- |
| Every application after warmup | Budget | 175 | Pass |
| Every 16th | 137 | Budget | Budget |
| First 128, then every 7th | Budget | Budget | Pass |
| After 32 misses, every 16th until a hit | Budget | 175 | Pass |
| After 32 misses, every 32nd until a hit | 137 | 175 | Pass |
| 32 of each 1,024 | 137 | 175 | Pass |

The last two policies completed both inputs. The fixed window bounds
the lookup count independently of the hit distribution. On a balanced
tree of 131,071 distinct applications the new test finds both end
members with 4,096 steps and confirms exhaustion with 128. The older
shared tree checks 28 levels of repeated doubling and a final distinct
member with 256 steps. This test covers lookup pressure and membership.
The separate recursion tests still check the termination decision.

Would a shorter window retain enough sharing on other imported proofs?

## Membership specification

[MemberVisits](../../agda-oxide/semantics/elab/datatypes/termination.agda) models
one mutual member at a time. A hit needs evidence of a completed visit
of the same subtree and inclusion of its result in the present set.
Under those assumptions, induction on the visit shows that any mix
of misses and hits agrees with scanning both children. This is a
specification proof. Physical identity, table updates, step costs and
guarded call collection remain implementation obligations.

Agda 2.8.0 accepted the full file with --no-libraries --double-check.
All four Ag2O modes checked 270 definitions. In the isolated module,
ignoring the right child in scan failed the preservation proof.
Allowing an absent set to include a present member made stable
incomplete. Agda and all four modes rejected both changes.
