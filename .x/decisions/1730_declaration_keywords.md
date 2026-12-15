# Match declaration keywords once

The cursor already checked layout and identified a keyword. Repeating
`Cursor.word` for each declaration form checked visibility again and made
the last forms pay for every earlier one. Use a string match with shared
arms for unquoting and record directives. Give `open` and
`interleaved mutual` their own readers.

Only `data` depends on the enclosing interleaved block. Match it directly
with `Lex.matches` at that boundary. Both `data` and `record` need raw
lookahead even across a layout boundary. The secondary keyword after
`open` still has to be visible. Preserve the first token for all three
opening forms and leave the declaration budget and end check in place.

Copy the other keyword spellings into a fresh local buffer and give up
mutable access after its first write. The lexer classifies a fixed set of
keywords, currently at most 15 bytes. OxCaml's `exclave_` gives the
caller a local string for the match. No syntax node retains that string.
If the lexer ever admits unbounded keyword spellings, revisit this bound.
An exploratory `Static_map` also avoided heap traffic on lookup. It needed
a second vocabulary of grammar tags and a table built at module startup.

## Evidence against 51eda6bee

Extend the [parser module comparison](1590_parser_modules.md) with 4,480
inputs. Cross the 56 scanner spellings with five declaration contexts and
16 endings including trivia, outdents, invalid bytes and unfinished forms.
Across 43,463 inputs, 11,368 files, 32,093 errors and two resource failures
agreed. Source bytes, token spans through EOF, lexical diagnostics, concrete
syntax and parser diagnostics serialized to identical 108,982,083-byte
streams. Their SHA-256 was
`cf5033215f93f4e9efda0e19c4c0c4e90bcedf9fd7a6a0570e8fc94d653101cc`.

On 27 sources vary depth from 0 to 10 and nodes from 0 to 64. Compare
7,448 successes, 5,563 errors and 6,294 resource failures including the
diagnostic token and message. All results agreed. The focused tests
exercise interleaved constructors, record patterns, opening layout and
unsupported keywords.

[Native measurements](../bench/history/2026_12_15_declaration_keywords/README.md)
cover all the measured allocations, the alternative dispatch experiments
and paired CPU times.
