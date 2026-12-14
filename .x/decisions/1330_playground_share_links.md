# Share playground code through the link's fragment

The owner asked for share links in the playground. The site is static on
GitHub Pages, so there is no server to store shared code.

## Decision

- Share puts the document in the URL fragment and copies the link. The
  fragment never reaches a server, and the page reads it before the first
  check, so the link opens on the same code and diagnostics.
- The format is `code=1d.<base64url>` for the deflate-raw compressed UTF-8
  source, using the browser's `CompressionStream`, and `code=1u.<base64url>`
  for the uncompressed source where that is missing. The leading `1` versions
  the format, so a later one can take another prefix while old links keep
  working. `example=<id>` is added while the source is an unchanged example,
  so the link also restores its title and menu entry.
- A link carries at most 64 KiB of decoded source. Decompression stops at that
  bound, so a short link cannot expand without limit, and the encoded length
  is bounded before decoding. Text must be valid UTF-8, and an example id must
  look like a module name.
- A malformed, oversized, or undecodable link leaves a notice under the
  description and opens the default example. Shared code is only placed in the
  editor's model and the title is set as text, so nothing in a link is
  rendered as HTML or run.
- Choosing an example clears the fragment, and a link pasted into the address
  bar of an open page opens its code.

## Evidence

[The unit tests](../../apps/website/playground/src/share_link_test.ts) round-trip
Unicode-heavy Agda source, the empty source, and the 64 KiB bound in both
encodings, refuse a larger source, refuse a short compressed link that inflates
to four times the bound, and report corrupted, truncated, unknown-version,
non-UTF-8, and oversized links as invalid. The
[browser test](../../apps/website/playground/browser_test.js) shares an edited
module with one error, opens the copied link in a new page, and finds the same
file name, source, and diagnostic. It also shares an unchanged example by name
and opens a broken link on the default example with its notice.

## Open questions

- Whether long links need a shortener. A shortener would need a server.
