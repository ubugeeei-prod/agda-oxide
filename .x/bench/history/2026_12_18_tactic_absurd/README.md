# Resolving tactic instances before an absurd split

Release builds `lineBase` (80d5b5ba1) and `tacticStep` checked the
same four agda-prelude controls and used the same command as the
[functor measurements](../2026_12_18_local_functor/README.md).
All outputs matched in the [first run](controls.tsv) and the
[repeat](repeat.tsv). User CPU ranged from 0.35 to 0.36 s before
and 0.34 to 0.37 s after. The first changed process took 1.10 s
of wall time. All others took at most 0.38 s. Peak RSS reached
54,345,728 bytes before and 54,411,264 after.

In a separate diagnostic copy of Tactic.Nat.Refute, request
`withNormalisation true (inferType prf)` and apply the macro to
the successor case of less-one-is-zero. Agda 2.8.0 with double
checking accepts it. Reference mode previously could not decide
whether refl applied and now checks the eight definitions. The
unchanged package does not request normalisation. Its original
reflection still needs the syntax of the constructor field domain.
