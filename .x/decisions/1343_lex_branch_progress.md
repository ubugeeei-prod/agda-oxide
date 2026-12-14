# Prove that every branch of scan_one moves forward within the source

[`1339`](1339_lex_position_tiling.md) proved that the scan loop tiles the
source for any step that moves at least one byte and stays within the
source. It left that property of `scan_one` to tests. This record proves it
for the branch structure of [`lex.ml`](../../agda-oxide/syntax/lex/lex.ml).

## The byte classes

`Classes` writes the ASCII part of `flags` (`word_flag`, `space_flag`,
`plain_flag`, `control_flag`) from `Utf8.is_space`, `control` and
`special`, as `lex.ml` builds the table. `reaches-word` is the condition
under which `scan_ascii` falls through to `scan_word`: not blank or
space-flagged, not a line end, not control, not one of `( ) { } . ; @`,
and not a quote. `last-branch-is-word` checks for all 128 codes, by
evaluation, that such a byte has `word_flag`. `scan_word` therefore takes
at least that byte, and the fall-through never emits an empty token.

## The branches

`Branches` follows `scan_one` and its helpers over positions. They are
`advance` (one decoded scalar, or CRLF when the LF is present), `bump`,
`skip_plain` (`text_scan` proves the word-at-a-time skip equal to this
one), `scan_space`, `scan_word`, `scan_line_comment`, `scan_nested` with
its depth, `scan_quoted` with escapes and gaps, `scan_ascii` with its
lookahead, and the BOM, invalid-UTF-8 and Unicode-space branches.
`Utf8.decode` is a parameter with the contract that
[`utf8.agda`](../../lib/text_utf8/utf8.agda) proves: below the end, a
decode consumes at least one byte and never passes the end.

* `advance-mono`, `bump-mono`, `skip-mono`, `cycle-mono`, `nested-mono`,
  `quoted-mono`, `scan-ascii-mono` and the others: every helper keeps the
  position between where it started and the source length.
* `space-progress`, `word-progress`, `line-comment-progress`,
  `nested-progress`, `quoted-progress`, `ascii-progress`: each branch moves
  at least one byte from its first byte.
* `scan-one-progress`, `scan-one-within`: so does `scan_one` in every
  branch, BOM and CRLF included.
* `token-width-positive`, `token-width-within`, `scanner-tiles`,
  `scanner-lossless`: the width `emit` stores satisfies the hypotheses of
  [`1339`](1339_lex_position_tiling.md). The scanner as written therefore
  tiles every source, and its token spellings reproduce the source.

The model checks the end inside each primitive, where `lex.ml` relies on
its callers' checks. Each loop takes the source length as fuel, and every
iteration that continues moves at least one byte. The nesting budget,
which raises `Resource_exhausted` and returns no tokens, is not modeled.

## Evidence

Agda 2.8.0 checks the file with `--safe --without-K --double-check`. ag2o
checks it in all four evaluation modes (344 definitions) in about 0.1 s.
ag2o rejected two mutations: dropping the one-byte branch of `( ) { } . ;
@`, which sends `(` to `scan_word`, and a newline that does not move. A new
case in `lex_test.ml` scans every byte value followed by each of 18 tails
that meet the lookahead and the end of the source. It also scans delimiter
prefixes, BOMs and escape gaps cut at the end, and checks each token's
start, length and spelling.

## Adding a scanning mode

A new mode, such as the planned markup lexing, adds its helpers to
`Branches` with a `-mono` and a `-progress` lemma each, and one arm to
`scan-one`, `scan-one-progress` and `scan-one-within`. The tiling and
lossless theorems then apply without change.
