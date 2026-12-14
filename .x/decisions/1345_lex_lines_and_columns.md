# Prove the lexer's line and column arithmetic

[`lex.mli`](../../agda-oxide/syntax/lex/lex.mli) documents that a token
records the one-based line and column of its first byte, and that tabs
advance the column to the next multiple of eight plus one.
[`lex.ml`](../../agda-oxide/syntax/lex/lex.ml) moves the place in
`advance` one scalar at a time. The bulk paths of `skip_plain`,
`scan_word` and `scan_space` add the number of plain bytes they skip.

## Model and proofs

* `rem8`, `div8`, `rem8-split`, `rem8-below`: `n land 7` and its quotient
  for natural numbers.
* `tab-stop`, `tab-stop-next`, `tab-stop-aligned`, `tab-stop-moves`: a tab
  from column `1 + m` moves to column `1 + 8 (q + 1)`, where `q` is the
  quotient of `m` by 8. That column is one past a multiple of eight,
  strictly after the old column, and at most eight columns on.
* `step-place`, `walk`, `walk-++`: `advance` as one step per scalar. A
  line end starts the next line at column 1, a tab moves to the tab stop,
  and any other scalar moves one column. Walking a prefix and then the rest
  is walking both, so the place a token records is the walk over every
  scalar before it.
* `walk-plains`: a run of plain scalars moves the column by its length and
  keeps the line, which is what the bulk paths compute.
* `walk-line`, `crlf-once`: the line is one more than the number of line
  ends walked over, and CRLF is a single line end.

Agda 2.8.0 checks the file with `--safe --without-K --double-check`. ag2o
checks it in all four evaluation modes (412 definitions). ag2o rejected a
mutation that computes the tab stop from the column instead of
`column - 1`. A new case in `lex_test.ml` scans 1,500 random texts. They
are built from ASCII, tabs, LF, CR, CRLF, two-, three- and four-byte
scalars and malformed bytes. For every token the case compares the
recorded line and column with a reference walk over the scalars before it.

The model reads multi-byte scalars as one scalar each, as `advance` and
`scan_word` do. It does not model the decoder, and the executable case
covers that path. The model and the case do not show that `lex.ml` refines
the model.
