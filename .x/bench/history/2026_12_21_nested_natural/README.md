# Refine a nested eta field with a natural literal

The two indexed singleton example from the weak sum investigation
also fails when a constructor fixes the second index at zero.
The same declaration with a separate natural datatype already
succeeds. With this change the builtin version works for both
zero and one. A wrong branch result still fails. The reduced
controls agree with Agda 2.8.0 with double checking. Lint and
1,949 native cases passed. This change adds no package paths.

The [eight runs](controls.tsv) compare eaa3919de with this change
on Abstract Binding Trees' Substitution module, one job, compact
diagnostics and the reference evaluator. Both builds checked 154
definitions. Mean user CPU went from 1.1975 to 1.205 s and maximum
RSS from 203,440,128 to 203,423,744 bytes.
