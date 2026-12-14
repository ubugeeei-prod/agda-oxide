# JSON

Parse and render strict RFC 8259 JSON for protocol messages. Parsing and
rendering bound bytes, values, and nesting depth, and report exhaustion
distinctly from malformed input. Object members keep their order and their
duplicates; looking up a name that occurs twice is an error, so a consumer
never silently chooses between conflicting values. Numbers keep their exact
lexeme, and only integer lexemes in the machine range convert to integers.
Nothing here depends on a third-party package.

The safe model, over tokens for scalars and arrays, proves that parsing
inverts rendering for every value within the nesting limit, that values within
the limit that render alike are equal, that whatever the parser accepts is
within the limit, and that with no level left no value is read. For member
lookup it proves that within `max_fields` the answer is the absent member, the
one value, or `Duplicate_member`, and that past the budget no value is
returned. For `integer` it proves that the 20-byte guard never refuses an
integer in the machine range, that integral lexemes read exactly as
`int_of_string_opt` reads them, and that fractions and exponents are refused.
It does not model strings, numbers, or objects at the byte level.
