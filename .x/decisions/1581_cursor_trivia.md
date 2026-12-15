# Visit significant tokens using the stored trivia bit

[Cursor construction](../../agda-oxide/syntax/parse/cursor.ml) uses the
[significant token count](1520_lex_trivia_count.md) to size its packed
index. Filling that index used to decode each token kind, classify it as
trivia or significant and then look up the line of each significant
token separately.

Keep the packing and index allocation in the cursor. Have the
[lexer](../../agda-oxide/syntax/lex/lex.ml) visit significant tokens
directly. Both passes test bit seven of the same kind bytes. Only the
occupied range `[0, count)` is read, so the kind byte and the line field
are present on every visit. Neither spare capacity nor virtual EOF can
become a parser entry.

The visitor receives the next dense position, the concrete token index
and a line-start flag. Compare the current starting line to that of the
previous significant token, ignoring intervening trivia. The initial
line is zero because concrete source lines start at one. The callback is
borrowed for the traversal. Inlining keeps the cursor's write in the loop
without retaining a closure or adding a second index.

The [single-process trials](../bench/history/2026_12_15_cursor_trivia/README.md)
found that a per-index accessor saved less time and had mixed parser
results. The visitor reduced median cursor construction time by
16.24–20.24% across four groups, with equal managed allocations in every
pair. The effect on complete type checks remains unmeasured.

[Native tests](../../agda-oxide/syntax/lex/lex_test.ml) check the count,
visit order and line starts for all eight-bit masks and tails, a mixed
source with malformed input and a dense allocation budget. The
[`significant-size` proof](../../agda-oxide/syntax/lex/lex.agda) relates
the abstract projection and count. Packed byte access and native line
flags have executable conformance checks.
