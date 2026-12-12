# Resolve overloaded path constructors by the carrier

With named field modules (`93dc93fe`), the pinned Cubical
`HITs.SetQuotients.Properties` reached line 361. Both the set quotient
and the type quotient export `eq/`. Their operands agree. The path
expected by `cong` determines which quotient owns the constructor.

Follow the existing constructor target check in `datatypes.ml`. Open a
path family at a fresh interval variable when looking for the result
datatype. Keep descending through functions and nested paths, charging
each step. Use only the head to filter candidates. Parameters, the
whole family and both endpoints remain subject to ordinary checking.
If the carrier is unknown, a later operand can determine it through the
existing postponed constructor check. An unresolved choice still fails.

Agda 2.8.0 and agx agree in safe Cubical mode on direct paths, functions
returning paths, a path under congruence, paths determined by either of
two later arguments and a square. They reject swapped or unequal
endpoints, a foreign datatype, an abstract dependent family and a
carrier left open.

The original root reaches line 669 with this change, where a hidden
as-pattern is counted as an explicit operand of a copattern.
After also including the separate copattern fix, the unmodified module
checks all 312 definitions and the SetQuotients re-export checks too.
See the [paired measurements](../bench/history/2026_12_13_overloaded_path_constructors/README.md).
