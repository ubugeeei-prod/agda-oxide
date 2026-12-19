# 2723. Generalized functions between universes

For a variable declared with a type such as `Set u → Set v`,
allow the two identifiers in its written domain. Keep the existing
check of the complete generalized telescope and result. A bare
underscore still does not establish a sort.

Agda 2.8.0 and the release accept a pair of such variables and an
identity function using one of them under fatal warnings. The old
checker refused the variable declaration. See the
[control](../bench/history/2026_12_19_universe_maps/README.md).
