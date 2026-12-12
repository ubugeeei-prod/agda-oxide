# Preserve the type of a reflected application

At `815ec7a6`, 568 of 1,257 roots in Cubical f92da774 ended in
`Kernel.Unsolved_metavariable`. In Reflection.RecordEquiv line 271,
`inferType (def name [])` inserted the hidden parameters of Example0.
The subsequent normalisation demanded the sort of a type containing
the freshly introduced holes.

Use ordinary application inference for reflected definitions and
variables under inferType. Insert implicit arguments needed to reach
supplied operands and keep trailing hidden binders. Check the operands
and all other uses against their expected types. Normalise a withheld
type by unquoting it first and requiring the result to be representable.
Keep unreduced withheld terms opaque. Compute a reflected product's
sort from both checked sides since a dependent level can require Setω.
When a sort remains unknown, report unsupported reflection outside
catchTC recovery. No new kernel typing rule is needed.

Agda 2.8.0 and agx agree on the hidden record parameter, a partially
applied function, a level-indexed family and rejection of a normalised
unknown under catchTC. RecordEquiv reaches generated projection patterns,
which still need support. See the [shared control](../bench/history/2026_12_13_reflected_sorts/README.md).
