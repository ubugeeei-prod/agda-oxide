# 2220. Share inferred carrier levels with sealed local signatures

In Equality's `H-level.Closure`, an inferred local record supplies the
carrier for a later opaque signature. The carrier still refers to
metavariables belonging to the enclosing declaration. Inferring its sort
again leaves fresh level holes in the signature and triggers a spurious
missing signature diagnostic.

When checking a deferred local opaque or abstract signature, look for
an older typing obligation for the same carrier. Require a solved new
type, an open new level, matching tails of both environments, and
read-only conversion of the carrier types. Use ordinary unification for
the levels. Both typing obligations remain subject to final checking.
Skip cumulativity, rewriting and operand capture. Limit the search to
64 recent obligations on each side and 16 intervening binders, charging
the checker for each visited entry.

Agda 2.8.0 with `--no-libraries --double-check` and Ag2O agreed on
seven valid and fourteen invalid reductions. Controls include distinct
outer parameters, fresh inner types with inferred and written sorts,
a higher universe, an unrelated opaque declaration, and a hole in the
proof body. No remaining signature or proof hole is discharged by the
search.

[Fixture verification and control](../bench/history/2026_12_16_local_signature_levels/README.md)
