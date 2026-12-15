# Occurrences in applied path constructors

In Cubical.Experiments.HAEquivInt.Base, the coherence square connects
`λ i → suc (pred-suc z i)` and `suc-pred (suc z)`. Its starting corner
is `suc (pred (suc z))`. The [existing corner rule](0909_computed_square_edges.md)
only admitted a single point applied to fields. Under the same check
that the family is independent of the interval, allow trees of fully
applied earlier points of this datatype with constructor fields as
leaves. Check each node against the work budget and keep pending
siblings off the call stack. Arbitrary neutral applications in the
corner remain unsupported.

That change alone exposed a spurious mixed occurrence. Path application
in agx stores a hidden level and family, both endpoints, the path and
the interval. The family mentions the datatype being defined. Treating
it as an ordinary function argument made the checker reject the square.

Follow the `Con` and `IApply` cases of [Agda 2.8.0's occurrence
analysis](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/Positivity.hs#L476-L508).
For a fully applied path primitive with a constructor head, traverse
the constructor and its arguments, both endpoints and the coordinate
at the enclosing polarity. The type annotations are absent from
`IApply`. Keep the conservative rule on other heads. This does not
change the treatment of `PathP` as a field type.

The [occurrence model](../../agda-oxide/semantics/elab/datatypes/positivity.agda)
proves that the combined test rejects exactly when at least one of the
four sources rejects under the enclosing use. The model assumes the
sources are identified correctly. Native refinement remains open.

Agda 2.8.0 and all four agx modes accepted the original eight definitions
and their re-export. On ten reduced examples, Agda with double checking
and the same four modes accepted three and rejected seven. The latter
include one invalid square, four incorrect side computations and
negative occurrences in the constructor argument and coordinate.
Agda reports unequal terms for the malformed square while agx reports
an unsupported constructor. See the [paired measurements](../bench/history/2026_12_13_path_occurrences/README.md).
