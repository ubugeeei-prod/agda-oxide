# Count eight trivia flags per load

[Cursor construction](../../agda-oxide/syntax/parse/cursor.ml) first asks
[`Lex.significant_count`](../../agda-oxide/syntax/lex/lex.ml) for the
size of its index. The byte loop took about 0.69 ms of 3.97 ms in a
control pass over 101 processor sources. Keep the existing packed token
kinds and the exact allocation size. Read eight kind bytes at a time.

Shift the high bit of each byte down seven places and mask off every
other bit. This leaves eight base-256 digits of value zero or one.
Multiplication by `0x0101010101010101` puts the sum of those digits in
the high byte of the low 64 bits. Each partial sum is at most eight, so
there is no carry. Reversing byte order leaves the sum unchanged.

The load uses the same native-endian primitive as
[`Bitset`](../../lib/bitset/bitset.ml). It runs only when at least eight
concrete tokens remain. Count the last zero to seven bytes individually.
Neither unused capacity nor the virtual EOF contributes. The sum stays
within the concrete token count. The public `zero_alloc strict` contract
and token storage are unchanged.

[Paired native measurements](../bench/history/2026_12_15_lex_trivia_count/README.md)
cover counting alone, constructing the cursor, and scanning plus cursor
construction. The [tests](../../agda-oxide/syntax/lex/lex_test.ml) enumerate
all 256 trivia masks and all tail lengths at exact capacity.
[`significant-size`](../../agda-oxide/syntax/lex/lex.agda) relates the
abstract flag count to the parser's projection. The machine-word arithmetic
has executable conformance tests. A formal refinement of the packed
representation and the effect on whole-program checks remain open.
