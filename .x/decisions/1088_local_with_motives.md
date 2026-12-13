# Infer the motive of a local with-clause from its use

A local helper with signature `_` and no arguments still splits a
scrutinee in a with-clause. In full cubical mode with two levels the
split needs the sort of its motive. Reuse the existing postponed local
definition queue until the enclosing use supplies that type. Retain
the ordinary fibrancy, coverage, type and cycle checks.

Six controls agreed with Agda 2.8.0 across all four evaluation modes,
including strict codomains, a wrong branch, a dependency cycle and a
missing case. The originals of OperationsNat and NatVec passed in all
four modes. For the [performance control](../bench/history/2026_12_13_lossy_unification/README.md)
both motives were written explicitly in a scratch copy.
