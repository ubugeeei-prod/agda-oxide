# 2921. Check forwarded rewrite relations and rigid equality endpoints

The pushout rules use an alias of the registered equality relation.
Require a transparent function forwarding every argument, including
implicit parameters, to that relation in order. Require a direct body
with no competing rewrites. Use the original endpoints in the ordinary
rule checks. Reversed arguments and reducible left sides still fail.

The resulting proof invokes equality erasure on a rigid projection
applied to a variable. Compare the same rigid head, field numbers,
projection identifiers and all application operands recursively.
Charge the traversal. Preserve waiting on unresolved arguments and
leave different or undecidable spines blocked. Keep the restrictions
on lambda bodies and eta conversion from decision 0664.

The focused suites passed 1,038 cases including negative endpoints
and the sharing and step checks. Can an alias with an extra parameter
be handled while retaining the written endpoints? See the
[measurements](../bench/history/2026_12_21_rewrite_relations/README.md).
