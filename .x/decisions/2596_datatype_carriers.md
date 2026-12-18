# Check generalized carriers of unary datatypes

Cubical Mini declares values of type `Maybe A` and `Tree A` where
the carrier A depends on a generalized universe level. Agda 2.8.0
accepts both declarations under warning errors. Replacing the type
with a bare hole produces CantGeneralizeOverSorts.

Use the completed datatype's checked signature. Require two parameters
and no indices, a level followed by a carrier in that universe and
a result in the same universe. The application must supply the
earlier level and a parameter whose declared type is a universe.
The ordinary argument check establishes level agreement. Keep
other signatures on their existing paths.

The regression exercises an imported builtin and a local datatype
and preserves rejection of the open sort. All 81 declaration cases
and both differential tests passed.

[Verification](../bench/history/2026_12_19_datatype_carriers/README.md)
