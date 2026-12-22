# Compare a withheld function and a variable at a singleton

Squash.Erased-matches at 33:20 compares two erased boxes. One
contains the result of an opaque map and the other contains a
variable. Their field type has eta and only a proof field.
Conversion already treats two withheld functions as neutral at
such a type. Apply the same test to each side independently.

Require a sealed function with a withheld body and the matching
undefined blocker. Pending definitions and calls waiting on a
metavariable still do not qualify. Keep the type-directed singleton
check and the original rules for record fields.

All ten probes agreed with Agda 2.8.0 with double checking in
all four modes, including both orders, an unboxed comparison,
a relevant data field and a record without eta. The focused suites
passed 656 cases. The workspace passed 9,326 tests and 477 safe
specifications. Both tactic modules passed. The reference run of
Squash.Erased-matches checked 825 definitions. Will the other
modes agree within their default limits?

See the [control measurements](../bench/history/2026_12_23_opaque_singleton_comparison/README.md).
