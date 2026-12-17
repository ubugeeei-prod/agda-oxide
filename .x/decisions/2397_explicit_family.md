# Keep the family call when its result is an explicit function

The reduction of Cubical.Homotopy.EilenbergMacLane.Properties:697
compares a family blocked on a successor index with the same family
at one. The expected type computes to a function. Keeping just that
function erased the index needed by the [lossy comparison](1151_blocked_calls.md).

Keep the call for explicit function results at the existing comparison
boundary. Hidden and instance binders still reduce for insertion.
The call trial must validate the resulting images before it can commit.

Agda 2.8.0 and all four modes agreed on 13 variants, including explicit
indices, a different family, a wrong index and disabling lossy inference.
The positive reduction passed in 578 steps in all four modes and
exhausted 577. The forced core, elaboration and upstream verdict
suites passed 3,198 cases. See the [controls](../bench/history/2026_12_17_explicit_family/README.md).

The full file still fails at 697:40. A second reduction with two unknown
universe levels reproduces the remaining comparison problem.
