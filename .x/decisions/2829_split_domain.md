# 2829. Expose the computed domain of a composition split

In the computation at PinSn line 271 a recursor splits on an iterated
sphere. Its domain is a call computing the suspension. The composition
already exposes the suspension but the split required a syntactic head
in the telescope.

Force the domain only after matching the split slot and owner. Require
the same data head and a path branch as before. This complements the
[carrier check](2362_computed_composition_carrier.md) on the operand.
The regression chooses a circle by Boolean elimination and composes
its loop into Set. Changing the image of the loop still fails at i0.

The full computation proceeds to transport across a universe composition
with an additional face. How to account for that wall remains open. See the
[control](../bench/history/2026_12_20_cubical_split_domain/README.md).
