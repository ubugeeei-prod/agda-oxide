# Check constructor queries and branches inside reversible trials

The reference evaluator at `37b5923d6` reports pending obligations
in Tactic.Case at 56:15. This change with field replay on the same
base checks all 62 definitions in every evaluator. Ordinary Agda
2.8.0 accepts the module in 25.48 s. With double checking, Agda
stops in Functor.Core at 31 before reaching the tactic. The
standalone telescope, branch and projection examples pass double
checking. Coverage is counted separately after the combined build.

In [ABBA controls](controls.tsv) on that base (A) and both
reflection changes (B) with one job and `OCAMLRUNPARAM=o=40`,
Assumption keeps five definitions and ClauseBuilder keeps 119.
Median user time changed from 5.765 to 5.210 s and 6.025 to
5.880 s respectively. Median RSS for ClauseBuilder increased
by 73,728 bytes and decreased by 8,192 bytes for Assumption.

On `2e014ffe6` with this change, lint and 1,855 named tests
passed, including 183 metaprogram cases.
With the section pruning update at `568971292`, all 1,039 cases
in the combined subset passed. The four Case runs still check
62 definitions. Reference used 5.78 s user and 368,181,248 bytes
peak RSS with the default runtime configuration.
