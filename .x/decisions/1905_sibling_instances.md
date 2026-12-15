# 1905. Bind a named instance when its signature enters the registry

Registration alone leaves the candidate invisible to a sibling defineFun
in the same unquoteDecl. Publish the named candidate once its signature
has checked. Publish ordinary names at completion as before. A temporary
freshName has no source binding. A rejected declaration still fails the
whole check. Declaring inside catchTC remains unsupported.

Pinned Agda 2.8.0 with double checking and all four evaluator modes accept
a generated function using a sibling instance whether its clauses come
before or after the sibling's. They reject a non-instance sibling and
reject a self-referential instance for termination. All 65 metaprogram
cases including the differential suite, 95 instance cases, lint, formatting
and the line audit passed. See [registration samples](../bench/history/2026_12_15_sibling_instances/README.md).

The original Agda Prelude Quote module advances to termination checking
of QuotableList. A handwritten dictionary whose single field delegates
to a structurally recursive worker exhibits the same discrepancy. No
new package path is counted for this change.
