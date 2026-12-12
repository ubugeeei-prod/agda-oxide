# Check a function path at a generic argument before projection

The retraction at line 256 of Cubical's propositional truncation
Properties module defines a path between functions by its fields.
Open function arguments again after each path in the result type.
When checking a face, specialize the family at the endpoint, then
apply the expected function to each fresh argument and extend the
body environment with the same argument. Preserve dependent domains
and check the resulting record field by field.

Native tests distinguish the two endpoints and reject a result that
works only at zero. The first remaining diagnostic at f92da774 is
an unresolved implicit argument at line 367.
[Control measurements](../bench/history/2026_12_13_nested_path_splits/README.md).
