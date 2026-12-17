# 2357. Replay two outer natural splits at a record path boundary

The doubly pointed [cup product](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/ZCohomology/RingStructure/CupProduct.agda#L68)
compares a function and a path field at each endpoint. Refining the
first index left the next split stuck. A neutral comparison then failed
even though Agda 2.8.0 checks each of the five clauses.

Recognize complete natural splits on an outer argument and the next
binder in both branches. Require two relevant bound variables of
natural type before the interval, with no index refinements. Count
the predecessor and reconstructed scrutinee in the compiled slots.
In the successor branch of the first split, inspect each branch of
the second for a complete split on the first predecessor.

Refine the second index first. Its branch determines whether the first
needs zero and successor or zero, one and a generic double successor.
This covers at most six cases, without splitting an unsplit predecessor.
Refresh the type, computed field and endpoint in the same context.
Use typed conversion at both endpoints. Other trees retain the existing
conversion path. Deeper and non-adjacent splits remain open.

The regression is an identity function with five clauses. Replacing
each branch independently by zero fails. Setting only one endpoint
to the constant function also fails at the corresponding end. Agda
2.8.0 and all four modes agree. The [specification](../../agda-oxide/semantics/elab/clauses/copatterns_path_fields.agda)
proves coverage of the two families of branches, without modeling
the case-tree recognizer or OCaml conversion.

See the [library and timing results](../bench/history/2026_12_17_cubical_paired_boundary/README.md).
