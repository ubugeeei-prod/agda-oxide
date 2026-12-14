# UTF-8 text

`agx-text` exposes `Text`, an immutable UTF-8 text type with borrowed views,
scalar traversal, and bounded construction.

`Text.t` guarantees immutable, well-formed UTF-8. Validation borrows existing
immutable storage; importing mutable bytes copies them first. Byte lengths,
scalar counts, and UTF-16 editor positions are distinct operations. Equality
preserves exact spelling without Unicode normalization. No grapheme or display
width is implied by a scalar count.

`Text.slice` borrows a scalar-aligned range without copying; its unboxed view
retains the parent. `detach` releases excess parent storage by copying only the
selected bytes. Scalar cursors and folds avoid intermediate lists and copied
suffixes. `Text.build` creates a buffer that accepts only validated text and
scalar appends, then publishes independent immutable values within an explicit
byte limit.

`Source.t` retains arbitrary bytes, including malformed UTF-8, for lossless
diagnostics. `Source.bytes` exposes an immutable byte view. `Build` and `Intern`
accept raw bytes, and `Intern.intern_text` also accepts a validated view.
Interning copies each new spelling so source buffers can be collected
independently of their symbols. `Index` converts between byte offsets and UTF-16
positions.

Text can contain NUL. OS paths and arguments require their own boundary checks;
they are not implicitly Unicode text or C strings. These infrastructure types do
not redefine Agda's target-language `String` or `Char` semantics.

| Module | Responsibility | Public library |
| --- | --- | --- |
| [`Build`](../text_build/README.md) | Reusable, bounded byte-string construction | `agx-text-build` |
| [`Intern`](../text_intern/README.md) | Owner-scoped exact byte spellings and validated text identities | `agx-text-intern` |
| [`Source`](../text_source/README.md) | Immutable snapshots and borrowed byte ranges | `agx-text-source` |
| [`Scan`](../text_scan/README.md) | Scalar and SWAR byte search | `agx-text-scan` |
| [`Utf8`](../text_utf8/README.md) | Scalar decoding, encoding, and malformed-byte recovery | `agx-text-utf8` |
| [`Index`](../text_index/README.md) | Bounded byte/UTF-16 position conversion | `agx-text-index` |
| `Inline` | Short byte strings packed into two unboxed fields, with shared immutable spill | `agx-text-inline` |
| [`Unicode`](unicode/README.md) | Character categories and simple case mappings | `agx-text.unicode` |

The design distinguishes bytes, scalars, ownership, and construction following
[this discussion of string design](https://zenn.dev/mod_poppo/articles/strings-for-new-language).
Native tests cover every Unicode scalar, malformed encodings, all slice
boundaries, parent retention, publication, quotas, and allocation-free reads.
The colocated model proves that texts form a monoid under append, that folds
traverse in order, that the one-byte boundary test accepts every cut between
scalars and rejects every cut inside one, that every offset is one of those
two cuts, so the test is exact, that the cursor loop of `fold_slice` and
`scalar_length` visits every scalar once and in order and ends within the byte
length, and that a view of a view is a view of the parent whose offsets add.
It is a sequence model, not a refinement of the native implementation.
