# Reflecting checked constructor field domains

Release builds `tacticStep` (509561065) and `fieldFinal` checked the same
four agda-prelude controls with the command used in the
[functor measurements](../2026_12_18_local_functor/README.md).
Output matched in the [first run](controls.tsv) and [repeat](repeat.tsv).
User CPU was 0.36 s before and 0.36 to 0.37 s after. Peak RSS rose from
54,444,032 to 56,033,280 bytes. The first changed process took 1.21 s
of wall time. Others took 0.38 to 0.39 s.

Tactic.Nat.Subtract.By now checks all 34 definitions in each evaluator.
The focused split tests also compare a literal with a definition reducing
to that literal. Both positive cases and both rejection cases agree with
Agda 2.8.0 using double checking.
