# 2362. Observe a retained carrier at a composition split

In [the circle case of PinSn](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/Homotopy/Group/PinSn.agda#L177),
applying the group operation to two loops specializes path composition
to the first sphere. A trace of the split in `helix` showed a retained
call to `S₊` with the already computed image `S¹`. Spelling the pointed
type as the circle and its base point exposed the datatype directly.

Extend [the carrier check](1281_composition_carrier.md) to inspect that
single image at the registered homogeneous composition. Compare the
definition head to the split owner. Keep the checks for operand capture
and active rewriting. There is no recursive search, new reduction,
metavariable assignment or change to the spine saved on failure.
The existing checks on the motive and path branches still apply.

The [regression](../../agda-oxide/semantics/elab/driver/elab_core_judgments_test.ml)
computes a two-point datatype from a Boolean and maps a split over a
composition at an open face. Only the image of the input point gives
a reflexive path. Both results agree with Agda 2.8.0 in all four modes.
The [measurements](../bench/history/2026_12_17_computed_carrier/README.md)
record the next failure in the original source.
