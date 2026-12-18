# Transport a captured proof into a rewritten with-expression

A local rewrite may precede a with-expression which consumes a proof
from the parent clause. The Nat completeness helpers in MLTT and
NonCumulative use this form. Inspect named applications in ordinary
scrutinees for enclosing arguments. Use the existing rewrite transport
for the first changed type, keeping the equation's dependencies and
the callee's captured prefix in place.

Agda 2.8.0 with double checking and the native test accept the reduced
example and reject a shifted index. The native test also rejects the
omitted rewrite. The pinned Completeness/Nat modules check 440
definitions in MLTT and 431 in NonCumulative/Ascribed.

See the [control measurements](../bench/history/2026_12_18_rewrite_with_scrutinees/README.md).
