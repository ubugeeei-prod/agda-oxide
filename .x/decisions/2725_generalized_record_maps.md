# 2725. Generalized records with universe maps

Generalizing a record parameterized by a function between universes
can put the full telescope in Setω. Check that the generalized inputs
are levels or functions between named universes, that every argument
is a bound variable and that the application saturates a defined
record without indices. Require the computed sort of this telescope
to be Setω or a universe with no open level. Keep the earlier small
universe requirement for pairs of object projections.

Agda 2.8.0 and the release accept the generalized family and its use
under fatal warnings. A bare underscore in place of the family still
falls outside this check. See the
[control](../bench/history/2026_12_19_generalized_record_maps/README.md).
