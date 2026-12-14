# Prove that lexing tiles every source by positions

`AGENTS.md` requires syntax storage to preserve all source bytes,
including trivia and malformed input. [`lex.agda`](../../agda-oxide/syntax/lex/lex.agda)
proved this for a byte-by-byte scanning rule with a state. The
restructured [`lex.ml`](../../agda-oxide/syntax/lex/lex.ml) (`d4bb9140`,
`66a8c4f0`, `f7306c77`) scans differently. `scan_one` uses lookahead and
moves by widths that `Utf8.decode` reports, and `scan_layers` interleaves
prose and code regions on one position.

## The ordinary scan

`scan` runs `while not (at_end tokens) do scan_one tokens`. `scan_one`
records `start = tokens.position` and moves the position past one token.
`emit` stores `start` and `tokens.position - start`, so every token is the
range between two consecutive positions of the loop. Each branch moves by
at least one byte and stays within the source. A malformed byte moves by
one, CRLF moves by two only when the LF is present, and a BOM is taken only
after `starts_with` sees its three bytes. `Loop` takes any width function
with these two properties.

* `Tiles p q ts`: the spans cover `p .. q` in order, each nonempty, each
  starting where the one before ended. `tiles-++` composes tilings.
* `loop-tiles`, `scan-tiles`: the loop tiles the whole source.
* `tiles-sum`, `slices-cut`, `tiles-lossless`, `scan-lossless`: the
  slices that the spans select are the consecutive cuts of the source, and
  they concatenate to it, for valid and invalid UTF-8 alike.

## Literate layers

`Layers` follows `scan_layers`. `consume kind stop` advances one decoded
scalar at a time while below `stop` and emits one token only when it moved.
`code stop` runs `scan_one` while below `stop`. Either may end past `stop`,
but never past the source. Every final branch of `lines` (`code length`,
`prose length`, `reject`) targets the source length.

* `move-reach`: a move reaches its target or stays where it was, and never
  passes the source.
* `consume-tiles`, `code-tiles`, `run-tiles`: each operation tiles the
  range it moved over, and so does any sequence of operations.
* `ends-at-n`, `layers-tiles`, `layers-lossless`: a sequence that ends with
  the source length tiles the whole source. Prose, delimiters, foreign
  blocks and code are kept in order, and the spellings reproduce the
  source.

The model does not show that each branch of `scan_one` has the width
properties. The executable cases check them.

## Evidence

Agda 2.8.0 checks the file with `--safe --without-K --double-check`. ag2o
checks it in all four evaluation modes (179 definitions). ag2o rejected two
mutations: a token one byte too wide, and an empty token emitted by a
`consume` that did not move. A new case in `lex_test.ml` builds 600 random
literate sources from fences, TeX environments, code, and noise bytes that
include invalid UTF-8 and form feeds. The lines end in LF, CRLF or CR, and
a BOM is optional. Each source is scanned as `.lagda.md`, `.lagda.tex` and
`.lagda`, and the case checks that the tokens tile the source and spell it.
The existing case checks the same for `scan` on 2,000 random byte
strings.

A case in `lossless_dump_test.ml` renders the token dump of 500 random
byte strings and decodes every leaf row. It checks that the rows' ranges
tile the source and that their quoted bytes spell it, which joins
`section-reads-back` of [`lossless_dump.agda`](../../agda-oxide/syntax/dump/lossless_dump.agda)
to the tiling proved here.

`Parse.parse` stores token intervals over the lexer's owner and keeps it
as its `tokens` field, so parsing cannot drop a byte. A further case in
`lossless_dump_test.ml` parses 300 generated programs that mix
declarations, comments, blank lines, tabs and CRLF. It requires the
concrete tree to keep the same `Lex.t` and the full `render` dump's tree
rows to spell the source.

These are specification proofs about a model and executable conformance
cases, not a refinement proof of the OCaml scanner.
