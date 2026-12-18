# Recover a sealed function sort from a local family

Checking a local map before its enclosing record can leave the
codomain family open. A sealed signature referring to the map still
needs the sort of its function type. Reuse an earlier solved family
obligation in the existing bounded search. Require matching explicit,
relevant domains and compare the two bodies at one fresh point before
computing the function sort. The family and all its constraints remain
owned by the enclosing declaration.

Agda 2.8.0 with double checking and the new build accept both opaque
and abstract local laws. Both reject the extra unconstrained binder
and a missing proof. The previous build rejected the positive cases.

Equality's Function-universe advances from the opaque law at line 2475
past the injection law at line 2506 to a hidden lambda at line 3128.
No partial check is counted. Peak RSS in the control grew by 573440
bytes while mean user CPU fell by 0.0225 seconds.

See the [control measurements](../bench/history/2026_12_18_sealed_family_sort/README.md).
