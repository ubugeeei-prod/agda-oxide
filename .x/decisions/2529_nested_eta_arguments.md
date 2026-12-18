# Recognize expanded function arguments under eta contraction

NonCumulative.Ascribed.Soundness.Properties.LogRel rewrites a gluing
family whose quotation supplies the universe argument as an expanded
function. A bare variable and its expansion must match at the same
position under the surrounding binders.

When peeling an application, accept a lambda argument only when it
applies the expected shifted variable to every new binder in order.
Check one nested expansion, charge the traversal and keep the existing
lowering check on the remaining head. Do not contract irrelevant binders.

Agda 2.8.0 with double checking and the new checker accept the reduced
rewrite and reject reversed, repeated or captured arguments. The
previous build rejected the valid case. Abstraction, auxiliary,
elaboration and differential tests passed. The original pinned module
now checks 584 definitions.

See the [control measurements](../bench/history/2026_12_18_nested_eta_arguments/README.md).
