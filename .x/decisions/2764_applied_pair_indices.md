# 2764. Applied function indices in path endpoints

The pair in Data.Quotient.Set.Properties contains a function f
and a proof ending in f x ≡ f y. A constant product candidate cannot
refer to f. Extend the [bounded index walk](2738_nested_instance_indices.md)
to recognize that head at either endpoint when the path carrier is
an outer abstract type. Require a single application and an index
introduced during the comparison. Leave projected heads, open
carriers and possible record eta to ordinary conversion.

Agda 2.8.0 and the release checker agree on the varying family.
With a constant family both reject an assertion that the fallback
was selected. Five native suites passed. The enclosing binder tactic
still needs quotation of a pending instance. See the
[control](../bench/history/2026_12_19_applied_pair_indices/README.md).
