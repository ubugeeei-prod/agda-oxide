# Compare a constant continuation with an opaque function

The conservative function comparison from [2420](2420_function_patterns.md)
blocked the beta rule for bind in Calf.Data.IsBounded. In a constant
continuation the result can already have a distinct rigid head.

Recover the postulate's result type using only arguments already captured
by preceding patterns. Open a nondependent result and an unused lambda
binder only when a structural scan of depth eight proves independence.
Charge visited applications, bound recursion and preserve waiting on
metavariables. At a non-eta datatype or neutral postulated carrier a
different definition head or literal rules out the function pattern.
Keep other comparisons undecided.

Agda 2.8.0 with --double-check confirms the literal and different-head
fallbacks. An empty eta record is a counterexample to an unconditional
fallback. Agda selects the function rule there. The native suite rejects
the incorrect fallback and still leaves that eta case undecided.
See the [control measurements](../bench/history/2026_12_18_constant_continuations/README.md).
