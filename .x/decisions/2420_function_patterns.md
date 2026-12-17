# Match an opaque function by its head and captured arguments

Calf.CBPV's bind/η passes ret with its hidden type argument supplied.
At a function type an opaque postulate applied to the same arguments
stays equal when both sides are applied to a fresh variable. Compile its
captured arguments with the existing pattern checks and match them with
the same binding array. Check for rewrite rules on the postulate again
at reduction time since another module may have added one.

Preserve blocking on metavariables. Leave other candidate functions
undecided to avoid falling through to a later rule when eta conversion
might make this one applicable. Lambda patterns and general higher-order
patterns remain unsupported.

Agda 2.8.0 with --double-check and the native suite agree on the hidden
argument example and reject a repeated argument instantiated at 1 and 2.
Calf.CBPV now checks 23 definitions. The evaluator and rewriting tests
and [chapter 40 controls](../bench/history/2026_12_17_function_patterns/README.md)
cover the surrounding matcher.
