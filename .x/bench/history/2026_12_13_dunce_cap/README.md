# Dunce cap

A scan of direct importers of the [previous 496](../2026_12_13_indexed_projection/README.md)
found three additional complete roots on upstream Cubical f92da774.
These were already accepted at 3e1de8d7. No further change to the
checker was needed.

Run `agx check --jobs 2 --diagnostics compact --eval-mode MODE --include ROOT`
with HITs.DunceCap.Base, HITs.DunceCap.Properties and HITs.DunceCap
as files under ROOT/Cubical, in that order. Reference, native, cached
and projection all checked six, thirteen and zero definitions with
identical output and no diagnostics.

Agda 2.8.0 checked the [499 paths](checked.txt) using the
[importer procedure](../2026_12_13_reflected_set/README.md)
with Checked254 and SHA-256
`3de347467e2f30a6237941ef8667d365c4e124d248683ca256da05b801798be3`.
