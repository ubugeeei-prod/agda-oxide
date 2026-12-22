# Check Erased.Without-box-cong in Equality

Check the re-exports that do not require an implementation of box
congruence. This root imports Erased.Stability and selects which
parameterised modules to expose. Run the root separately so that
its own export list is checked.

Agda 2.8.0 accepted the module. All four release evaluators agreed
on 247 definitions under the default budgets. Can consumers that use
the exported definitions also finish within those budgets?

See the [replay and cumulative inventory](../bench/history/2026_12_23_erased_without_box_cong/README.md).
