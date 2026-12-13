# Observe transported paths at record projections

In Cubical's Categories.Instances.Sets, the path computing univalence
for sets carries a pair of a type and its set proof. The proof at line
140 only observes the first field. Leaving a path application opaque
under that projection blocks the transport computation.

Open an eligible transported path at the stored interval when a field
is demanded. For homogeneous composition of an eta record, project
the base and both arguments of the wall at the same field. The wall
retains its irrelevant face witness. Check the actual projection,
arity and direct parameter position. Read the universe level from
the instantiated parameter domain and require the parameter itself
to denote a universe. Leave dependent composition open. Preserve
the ordinary neutral form during operand capture and rewriting.

The earlier transport through isEquiv needs a separate rule. Agda's
[record cases](../fixtures/git/agda/src/full/Agda/TypeChecking/Primitive/Cubical.hs#L537-L562)
distinguish pattern matching on a no-eta record. Mark an independent
function field of an explicit non-pattern no-eta record during
elaboration. Permit that plan only at the direct projection. This
keeps the existing checks for subsequent projections, relevant fields,
inductive records and finite universes.

Agda 2.8.0 with double checking and all four agx evaluation modes
accepted the two reduced computations. They rejected changing the
input record, enabling pattern matching on a neutral record, and
projecting the other component of a pair. See the
[original files and timing control](../bench/history/2026_12_13_record_composition/README.md).
