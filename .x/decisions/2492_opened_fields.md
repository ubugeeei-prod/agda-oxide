# Compute locally opened fields in abstract signatures

Miller's `Unification.Injections` opens an equalizer inside an
abstract signature. Sealing the local copy of the carrier turned
the same projection into two different types.

As for [pattern binders](1278_binder_projections.md), keep the local
forwarder transparent. Apply this only to projections copied into
the shadowing scope of an anonymous opening. Arguments have already
been checked. Restore the seal even on exceptional exit. Existing
definitions retain their unfolding permissions.

Agda 2.8.0 with `--double-check` and the local checker accept the
signature and reject both a different carrier and an attempt to
compute the abstract function outside its block. Both also accept
the pinned injections module. The local check covers 159 definitions.
Other local definitions remain outside this change.

See the [control measurements](../bench/history/2026_12_18_opened_fields/README.md).
