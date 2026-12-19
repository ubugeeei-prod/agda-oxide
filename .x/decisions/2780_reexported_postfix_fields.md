# 2780. Postpone reexported fields after a dot

The inverse projection in Cat.Displayed.Morphism is overloaded.
Its receiver has a binary relation as its type. The relation itself
is an instance projection and search waits on another untyped binder.
Forcing that search prematurely still leaves the receiver unknown.

Allow the existing [postponement](1574_delay_overloaded_postfix_projections.md)
for postfix candidates with recorded enclosing record and principal
position, retaining the projection-like, relevance and erasure checks.
Prefix applications keep the direct-field restriction. The existing
obligation selects the projection once the receiver is known and
checks both its type and value.

The reduced example agrees with Agda 2.8.0 on the reexported field,
an incompatible result and a record without a matching field.
The comparison in Cat.Displayed.Total remains open. See the
[package control](../bench/history/2026_12_19_cubical_mini_displayed_morphisms/README.md).
