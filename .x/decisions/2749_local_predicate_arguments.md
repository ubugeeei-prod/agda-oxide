# 2749. Delay local predicates with an unknown element type

In Data.Sum.Exclusive.Properties the local forward map supplies a
predicate and an element to an inverse action. Its reverse map takes
the arguments in the other order. Checking the body before the use
of the helper has constrained either domain blocks instance lookup.

In a cubical local declaration, delay a lambda with two explicit
unannotated names when one argument has an open function domain
and the other an open type. Use the same check on ordinary retries.
The final forced check still requires both arguments and full
instance evidence.

Agda 2.8.0 and Ag2O accept both binder orders and reject a mismatched
codomain. A separate example with no constraints on the result
remains unresolved in both. The inline version of the positive
probe outside a local declaration is still blocked in Ag2O. See the
[package run](../bench/history/2026_12_19_cubical_mini_exclusive_sum/README.md).
