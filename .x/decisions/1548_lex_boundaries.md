# Share consecutive token boundaries

[The lexer](../../agda-oxide/syntax/lex/lex.ml) used four 32-bit words
per token in addition to its kind byte. The source is a partition, so
the next token's start is also the previous token's end. Keep just the
start, line and column. Store one final offset after the occupied rows
when an ordinary or literate scan finishes.

## Safety and ownership

A buffer of capacity `c` now needs `12c + 4` field bytes. Limit capacity
to `(Sys.max_string_length - 4) / 12` as well as the existing token and
source bounds. Growth copies the occupied rows. The last offset is written
only at the end, so the leading pragma check uses the current scanner
position before the next start exists.

A concrete token at index `i` reads two native-endian eight-byte pairs
starting at `12i` and `12i + 8`. The second read ends at the exclusive
limit `12i + 16`, at most `12c + 4`. Each half is sign-extended as in
the individual 32-bit accessors. The last word is the next boundary.
Virtual EOF reads the scanner position directly. The snapshot still owns
the buffers and shares its source with green leaves.

## Evidence

[`read-span-starts`](../../agda-oxide/syntax/lex/lex.agda) proves that
for any tiling, storing the starts and the final offset recovers every
original span. Agda 2.8.0 checked it with `--safe --without-K --double-check`.
The proof uses natural offsets. The [native tests](../../agda-oxide/syntax/lex/lex_test.ml)
exercise the packed representation, including malformed last bytes,
unterminated comments, CRLF, Unicode, exact token limits, growth and a
dense allocation ceiling.

[Paired measurements](../bench/history/2026_12_15_lex_boundaries/README.md)
include the trials we discarded. A branch for the last token made
sequential reads 16–21% slower. With one shared final offset, reading
pairs and checking concrete indices first, scanning allocated 22–23%
less on the three groups. All three full syntax trials preserved every
token and every parser result. The effect on big-endian hardware remains
unmeasured.
