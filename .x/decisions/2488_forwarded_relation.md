# Recognizing a forwarded record relation

Agda reports Ord._≤_ for a call to _≥_ in divide-bigger. The checked
body still passes the inferred parameters of the projection explicitly.
For a completed projection candidate, require the record type itself
on the principal binder, with the original parameter variables in order.
Check the forwarding prefix including that binder. Remaining arguments
must be bare later variables. Keep the field arguments opaque.

Checking the body alone accepted a record type hidden behind an alias.
Agda 2.8.0 rejects the field-name probe there, as it does under
NOT_PROJECTION_LIKE. Both checkers accept a direct reversal and reject
the two counterexamples. All 112 macro cases and the reflection
differential pass. Numeric.Nat.Prime reaches line 206.

See the [control measurements](../bench/history/2026_12_18_forwarded_relation/README.md).
