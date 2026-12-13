# Pushout path induction

[Delaying a binder inside a path](../../../decisions/1044_pushout_induction.md)
lets the second operand of homotopySymInv determine the inner path.
Use the [previous procedure](../2026_12_13_pushout_flattening/README.md)
on upstream Cubical f92da774. Agda 2.8.0 checked the
[490 paths](checked.txt) using the
[importer procedure](../2026_12_13_reflected_set/README.md)
with Checked224 and SHA-256
`86a8b85eaa8b0a72bfe4b91f2f8a40bb9cc2fe6a5bb750e8a6bb361d5ee6e698`.

## Added roots

Checking these six roots together with two workers per mode gave
identical output across reference, native, cached and projection
evaluation. The paths are relative to Cubical/HITs. The three public import modules contain
no local definitions and still check their dependencies.

| Module | Definitions |
| --- | ---: |
| Pushout.KrausVonRaumer | 30 |
| Pushout | 0 |
| Cylinder.Base | 43 |
| Cylinder | 0 |
| MappingCones.Properties | 14 |
| MappingCones | 0 |

The four evaluators agreed with Agda 2.8.0 using double checking on
seven reduced cases. A path and an ordinary function both work as
the inferred carrier. Two wrong endpoints, a typed binder, a hidden
binder and a hole were rejected. The hole produced a boundary error
in agx and an unsolved metavariable in Agda. The original two
interpolation definitions also passed in each mode.

Pushout.PushoutProduct, Wedge.Properties and Join.Properties still
stop at Nullification.Properties line 38. They are outside the count.

## Equal-output control

Repeat the [control](../2026_12_13_pushout_flattening/README.md#equal-output-control)
against 9dd80c9b. Both builds returned identical output for
HITs.FiniteMultiset.Properties and HITs.S2.Base. Over
[eight pairs](pairs.csv) median wall time increased from 1,005 to
1,055 ms and median user time from 960 to 980 ms. Median peak RSS
rose from 130,195,456 to 130,203,648 bytes and retired instructions
rose 0.07%. The 484-root check was running concurrently.
