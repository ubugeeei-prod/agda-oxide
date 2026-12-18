# Check written implicit binders before specializing a relation

When a relation is checked against a sort, a lambda with a plain
implicit binder determines that its still unknown carrier is itself
a function type with a hidden input. If the other endpoint is checked
first, insertion can apply that endpoint to a fresh implicit argument
and fix the carrier to its result type. Check the written binder early.
Leave annotated domains, erased or irrelevant binders and pattern
lambdas on their previous schedules.

Agda 2.8.0 with double checking and the updated checker accept the
implicit equality with or without the unrestricted quantity and with
two implicit lambdas. They reject an explicit right binder and an
unrelated sort. The old build failed on the bare right endpoint.

The Equality reference check advances from line 3128 to an application
of a blocked relation at line 3763. This is still a partial check.

See the [control measurements](../bench/history/2026_12_18_implicit_relation_operands/README.md).
