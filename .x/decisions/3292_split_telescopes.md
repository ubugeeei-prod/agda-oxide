# Retain completed calls while refining ordinary function targets

Restrict the extension of [3067](3067_slice_identities.md) to a split
whose target is still a function type. Only do this outside opaque
and abstract unfolding contexts and without registered macros.
Terminal results keep ordinary readback at the top level. This
preserves the heads observed by reflection and by the opaque clause
snapshot that prompted [3291](3291_restore_split_readback.md).

The top-level test has another binder following the split. Its
depth-twelve result family exhausts 6500 steps without retention.
All four modes now accept it within that bound. The nested case
continues to check an invalid index and a low resource bound.
How much of the remaining work comes from conversion under the
later binders?

See the [control measurements](../bench/history/2026_12_21_split_telescopes/README.md).
