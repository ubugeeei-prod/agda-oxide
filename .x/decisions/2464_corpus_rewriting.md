# Reproduce the manifest's rewriting option in corpus checks

The corpus collector supplied include paths but missed the global
`--rewriting` option used in the [cart-cube inventory](../bench/history/2026_12_14_cart_cube/README.md).
The resulting infective import errors hid two accepted modules and
prevented 56 checks from reaching instance search in Kan.

Pass the positive rewriting flag when the fixture requests it. Preserve
the separate library discovery policy and record the option with the
existing snapshot arguments. Do not forward other Agda flags, including
options that Ag2O does not recognize.

With identical pinned sources, `corpus --fixture cart_cube --jobs 3`
now accepts Lib, Prop, Cofibs and Interval, exactly the four recorded
paths. All 63 checks complete. There are no new ledger entries. Tests
cover the mixed HoTT-Agda flags under explicit roots and the negative
option on TypeTopology.
