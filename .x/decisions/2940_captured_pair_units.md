# Infer a unit wrapper after a dependent pair split

A branch can have a unique result even when its context contains a
partially refined pair. Inverting that argument to introduce each field
separately can leave both the record and its field unsolved.

Use the existing singleton check for a unit or a unary wrapper of one.
Install only a closed constructor term on the original unsolved meta
with one binder per application. Keep the ordinary frozen and generalized
meta guards as well as the typed obligation. A projected spine, rewriting
or an active capture still takes the ordinary path.

Agda 2.8 with double checking accepts the wrapped unit and rejects the
same hole at a wrapper of natural numbers. The release checker agrees
on both and passed 91 index cases, 151 meta cases and the focused suites.
This addresses the reflexive branch of logical relation symmetry.
The separate neutral branch needs more inference work.

See the [control measurements](../bench/history/2026_12_21_captured_pair_units/README.md).
