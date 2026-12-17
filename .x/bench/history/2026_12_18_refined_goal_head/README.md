# Reflecting a fixed datatype after index refinement

The four agda-prelude [controls](../2026_12_18_local_functor/README.md)
produced identical output on release builds `holeFinal` (cd39a70db)
and `fixedHead` in the [first run](controls.tsv) and [repeat](repeat.tsv).
User CPU time ranged from 0.35 to 0.36 s before and 0.34 to 0.35 s after.
The first changed process took 0.80 s wall time. All others took 0.37
to 0.38 s. Peak RSS reached 55,967,744 and 55,853,056 bytes respectively.

Numeric.Nat.Properties checks both branches of sub-less and sub-underflow.
The next refusal at line 19 is a macro in a constructor argument.
