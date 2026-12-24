# Check a local proof after its use when its macro needs the goal

[Decision 3863](../../../decisions/3863_macros_wait_for_uses.md) checks the body of a
local definition after its use when a proof macro in it inspects an open path, and
compares the result of a constructor before a proof about its sides. A is `f59eae748`
and B adds the change.

## Coverage

`Algebra/CommRing/Localisation/Base` now passes, in about 14 s of CPU and 951 MB. A
stops at 149:29. Upstream Cubical `f92da774` reaches 1,073 of 1,257 modules. The 21
modules that import `Localisation/Base` get further and still fail, first in
`Localisation/UniversalProperty`.

| Recheck | Result |
| --- | --- |
| Recorded Cubical modules, through the 218 that no other one imports | 218 of 218 |
| Five additional projects, 1,908 recorded modules through 228 | 228 of 228 |
| Every agda-categories module | 501 of 502, `Fubini` fails as before |
| Native test suites under `agda-oxide/semantics` | all pass |

## Time and memory

The instructions of 28 files from all projects sum to 205,136 million instead of
205,090 million, which is 0.02% more. The largest single difference is +0.45%, in
`SystemF.agda`.

The 218 Cubical modules use 156,089 MB of peak memory in total instead of 156,444 MB.
Their CPU time sums to 2,462 s instead of 2,303 s, but that run always started B first,
while more processes were running. These modules looked slowest there. Run in the order
A, B, B, A they take:

| Module | A (s) | B (s) |
| --- | ---: | ---: |
| `Homotopy/Serre/LastMinuteLemmas/FinLemmas` | 95.5, 91.1 | 90.5, 90.1 |
| `Homotopy/Serre/LastMinuteLemmas/CWResize` | 92.6, 87.9 | 85.8, 83.7 |
| `HITs/FreeGroup/NormalForm` | 85.0, 81.2 | 80.6, 80.3 |
| `ZCohomology/Groups/SphereProduct` | 15.0, 14.4 | 15.4, 15.0 |
| `ZCohomology/Groups/S2wedgeS1wedgeS1` | 13.8, 13.9 | 13.9, 14.1 |
| `Algebra/CommRing/LocalRing` | 10.3, 10.4 | 10.5, 10.4 |
