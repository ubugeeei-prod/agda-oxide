# Five more Cubical modules

The checker at 5a0b2994 accepted the following imports from Cubical
f92da774 in addition to the [previous 514](../2026_12_13_wedge/README.md).

- Cubical.Axiom.ExcludedMiddle
- Cubical.Foundations.Pointed.Fiber
- Cubical.HITs.SetTruncation.Fibers
- Cubical.Modalities.Instances.Closed
- Cubical.Modalities.Instances.Open

Run `agx check --jobs 2 --diagnostics compact --eval-mode MODE --include ROOT`
with the five source paths in this order. Reference, native, cached and
projection produced byte-identical success lines with no diagnostics.
Agda 2.8.0 accepted the five imports using the
[importer procedure](../2026_12_13_reflected_set/README.md)
with module Checked332More and SHA-256
`1b0722810a14b5700947d072cbeb6790ef1bae77323850e3ce57b680fa835411`.

The [519 distinct paths](checked.txt) are a cumulative lower bound.
The pinned v0.9 results are tracked separately.
