# Match functions waiting for a fresh argument

Abstract Binding Trees uses substitution extension as a function
pattern in cons-seq-dist. Applying extension to a fresh variable
cannot reduce its defining clauses because they split on that variable.

Admit this shape in the existing function matcher when the case tree
binds all captured arguments and splits directly on the next one.
Exclude eta records, builtins and heads with their own rules. Keep
lambda comparisons conservative. Put the head checks in a private
compilation unit to keep the rule checker within its size limit.

Agda 2.8.0 with double checking accepts the positive reader example.
The new test also checks rejection of the wrong result. The pinned
module advances from line 125 to the projection check at line 133.
No new path is counted.

See the [control measurements](../bench/history/2026_12_18_rewrite_partial_splits/README.md).
