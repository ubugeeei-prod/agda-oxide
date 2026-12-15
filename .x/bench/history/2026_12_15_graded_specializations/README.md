# Graded specializations and the monoid test

The [previous ledger](../2026_12_15_graded_reduction/README.md) and
[three additional paths](additions.txt) give 3,472 distinct entries in
the pinned 9,424-module inventory.

- Graded Type Theory reaches 275 of 472. Agda 2.8.0 checked both roots
  with the two pinned libraries (fbe73619 and standard library 2a5a0dec)
  and no default libraries. With the same include roots and default
  limits, e65791e2f checked No-eta (1,082 definitions) and Zero-one
  (946 definitions) with one job in each of reference, cached,
  projection and native modes.
- stdlib-classes reaches 85 of 98. The [inline where fix](../../../decisions/2041_inline_where_layout.md)
  at 55fa3e4a1 admits Test.Monoid, checked by upstream Agda and all
  four evaluators (12 definitions).
