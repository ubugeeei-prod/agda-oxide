# Lossless lex

[`Lex`](lex.mli) exposes one scanner for ordinary and literate sources.
The [entry points](lex.ml) choose the scanner for a source.
[Literate scanning](literate.ml) finds the code regions and keeps the prose.
[Literals](literals.ml) decode on request, and [markup text](markup_text.ml)
reads as JSX does. [Token storage](tokens.ml) owns byte ranges, source
positions and resource limits. [Agda scanning](agda_scan.ml) recognizes
ordinary tokens and runs the main loop after leading pragmas. It passes over
[runs of bytes](runs.ml) at once, and asks [words](words.ml) and
[numerals](numerals.ml) for the kind of a spelling.
[Markup scanning](markup_scan.ml) handles the optional mode stack and splices.
Each module has a matching Agda specification and native test suite.

Two growing byte buffers store the tokens. One holds a byte per kind.
The other holds three 32-bit words per token for its byte offset, line,
and column, plus a single final offset. Each token ends where the next
one begins. Even at full capacity the last token can read its end from
the final offset. The collector skips both buffers and growth uses block
copies. Sources of 2 GiB or more are refused.

Token access returns an unboxed product. Only `text` and `literal` copy
spellings. Green leaves borrow the same source snapshot. Concrete tokens
partition every byte. EOF is a virtual zero-width token. Pragmas and
holes stay semantically visible, while comments and whitespace remain
available to tools. The high bit of a kind byte marks trivia. The lexer
counts those flags eight tokens at a time and checks the remaining bytes
individually. The parser uses the resulting significant token count to
allocate its index once. `iter_significant` reads the same flags and
visits only the tokens the index needs. It marks the first significant
token to start on each line.

Token storage starts with at most 64 slots and grows within the source
length and configured token budget. The virtual EOF uses no stored slot.

An ASCII byte is classified by one table lookup and never decoded. Names,
blanks, and the insides of comments are skipped in runs; only a tab, a line
end, the first byte of a delimiter, or a byte that starts a longer scalar is
looked at more closely.

Once the scanner recognizes the first scalar of a word, it advances by
that scalar's byte width and one column. If the word ends there, the
scalar alone determines the token kind. Longer words still go through
keyword, number, and mixfix checks, so `λ` is a lambda and `λx` is a name.

For comments and holes, the scanner skips whole words of ordinary ASCII.
The scalar path resolves delimiter candidates, control bytes, and short tails.

Scanning is iterative, including nested comments and holes. Source bytes, token
count, nesting, and retained diagnostic count have explicit limits. Suppressing
diagnostic text never suppresses the error state. Unicode scalar columns, CRLF,
tabs, and a leading BOM have explicit position handling. Malformed UTF-8 remains
recoverable in comments and literals as well as ordinary source.

Integer literals are `Decimal` digit runs, `Natural` literals with a `0x` or
`0b` prefix or `_` digit separators, and `Negative` literals with a leading
`-`. `natural` reads their magnitude from the source without copying and refuses
a value outside the machine-integer range. `literal` decodes the escapes of a
string or character token on request.

An `Exponent` token contains decimal digits, an `e` or `E`, and more decimal
digits. A leading `-` and an exponent sign (`+` or `-`) are optional.
`0x1e2` is a hexadecimal integer and `1E+` is a name. The parser joins
adjacent tokens across a decimal point. For example, `-9.0E-9` has three
tokens, `Negative`, `Dot`, and `Exponent`. Only the first token has an
integer magnitude.

Markup is an Ag2O extension. It is on only after a leading `OPTIONS` pragma
names `--html-syntax`, and then a word that starts with `html⟦` opens it.
Inside, a bounded stack of modes chooses the scanner for each token. Text
between tags is `Markup_text`, `<`, `</`, `>` and `/>` are tag delimiters,
tag and attribute names are `Name`s, and values are `String`s. A `{ … }`
splice is ordinary Agda whose braces nest, and a `⟧` between tags closes
the markup. `literal` reads text as JSX does. An unclosed block or splice is
a diagnostic at its opening token. Without the option, `html⟦` is an ordinary
name and no markup token exists. Once the leading pragmas are past without
the option, `scan` runs the Agda scanner alone, so ordinary sources pay no
mode check.

Later passes handle mixfix parsing and layout. Lexical success alone
does not establish that the program checks. The safe model proves, for
every scanning rule and input, that token lengths sum to the source length,
that every token is non-empty, that cutting the source at the token lengths and
concatenating reproduces it, and that recovery gives each byte its own token.
For every tiling, `read-span-starts` proves that reading consecutive
boundaries recovers the original spans. The model also proves that the
number of significant tokens is the size of their projection.
The byte-class table and buffers have native conformance cases. The markup
section of the model takes the scanner from a mode as well as the position.
It proves that every markup branch moves forward within the source, and that
the loop tiles every source whatever mode stack it keeps.
