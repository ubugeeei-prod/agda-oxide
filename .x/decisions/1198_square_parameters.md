# Infer the vertices of a square from its carrier

In Cubical.HITs.GroupoidQuotients.Base the constructor `comp//` uses
`eq// s j` as its moving side. The witness `s : R b c` determines
the hidden vertices only after the carrier fixes the omitted relation.
The square check encountered two unresolved metavariables where it
required rigid fields. Supplying the transitivity parameter explicitly
in the reduced example already made the old checker accept it.

When equations are pending for a parameterized, non-indexed constructor
with fields, open the second path at a fresh coordinate. If its carrier
is the declared datatype, run the ordinary parameter comparison and
retry pending equations before classifying the sides. Keep the final
target comparison, the coordinate independence check, all boundary
checks, positivity and the requirement to solve every constructor
metavariable. Indexed carriers still need their separate index check.

Agda 2.8.0 and the [constructor tests](../../agda-oxide/semantics/elab/datatypes/datatypes_test.ml)
agree on the inferred and explicit parameters. They reject substituting
a different transitivity witness, changing the fixed corner or the
moving edge, freezing the moving coordinate, and adding a negative
recursive field. The [RelationSquare proof](../../agda-oxide/semantics/elab/datatypes/datatypes.agda)
derives all four corner equations and the moving face at a generic
coordinate from the endpoint laws of a relation's edges. It assumes
typed witnesses and does not model inference.

Agda 2.8.0 checked the original Cubical f92da774 GroupoidQuotients
module and its imports with the library flags. Ag2O checked Base,
Properties and the public importer (6, 8 and 0 definitions) at the
default limits. The importer, the reduced example and the specification
also passed in reference, cached, native and projection modes.
