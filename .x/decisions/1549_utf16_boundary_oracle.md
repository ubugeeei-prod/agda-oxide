# Check UTF-16 positions against independent byte boundaries

Keep the current conversion code and document its recovery and limit
contracts in [the interface](../../lib/text_index/index.mli). The original
seeded test only generated valid scalars and LF. Extending its decoder
unchanged would miss boundaries. On OxCaml 5.4.0-ox9, a failed standard
decode consumes all three bytes of a truncated `F0 90 80`. The index
assigns one UTF-16 unit to each malformed byte.

Use the standard decoder's width and UTF-16 length only on success.
Otherwise advance one byte and one column. Handle line breaks separately.
Check every interior offset, all three inverse operations at boundaries,
and rejection inside surrogate pairs. Shift malformed encodings and
U+10FFFF through all 64 checkpoint alignments. Exercise EOF after a
truncated sequence at both an explicit byte limit and the default 16 MiB.

## Evidence

On `ce60bb23f` a separate native walk checked 19,765,654 offsets through
EOF on 75,723 inputs. These were all strings of zero to two bytes, all
triples from 18 valid, malformed and line-break fragments, 4,096 seeded
mixed inputs, a 16 MiB document and 999,999 CRLF pairs. It checked exact
and one-short limits, clamped ends, inverse positions and split pairs.
Across 1,862,233 prefix queries, resolved results agreed with full input
and stayed resolved as the budget increased. No discrepancy was found.

Two separate scratch changes survived the previous 15 cases. One consumed
a following continuation byte with a malformed multibyte lead. The other
accepted a split surrogate pair in the clamped inverse. The revised test
fails on each and passes on the unchanged implementation. These executable
checks leave the correspondence with the Agda sequence model open.
