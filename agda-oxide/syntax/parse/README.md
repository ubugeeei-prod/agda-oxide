# Concrete syntax parser

Parse a lossless token array into layout-aware concrete Agda syntax. Nodes keep
inclusive token intervals in their owner, never copied spellings, so
diagnostics, formatting, and elaboration share exact origins.

| Module | Responsibility |
| --- | --- |
| `concrete` | The syntax tree, its token intervals, and accessors |
| `cursor` | A position in the token array and layout blocks |
| `grammar` | Expressions, binders, patterns, and atoms |
| `directives` | `using`, `hiding`, `renaming`, and `public` after a module's name |
| `parse` | Declarations and the entry point |

Layout follows the column of the first token after a layout keyword. A later
line at that column starts a sibling item, a deeper line continues the current
item, and a shallower line closes the block. Closing delimiters, `in`, and
a `where` that would start an item also close a block. The top-level module
owns unindented declarations.

The cursor indexes only significant tokens. Each entry is one unboxed
32-bit word holding a concrete token index and a line-start flag. Layout
peeks read single lexer fields and reuse the original token array.

Operator applications stay raw atom sequences. Mixfix parsing depends on the
fixities and names in scope, so it belongs to semantic resolution, not to this
grammar. Clause left-hand sides, with-patterns, rewrites, and where blocks are
kept together on their clause; ellipsis expansion and with-clause nesting are
resolved later with the same scope information.

Supported: module headers and nested or anonymous modules, module aliases,
imports with `using`/`hiding`/`renaming`/`public`, data and record declarations,
record directives, fields, fixities, `postulate`/`private`/`abstract`/
`instance`/`mutual`/`variable`/`opaque` blocks, pattern synonyms, `syntax`
declarations, pragmas as
opaque tokens, dependent telescopes, quantifiers, lambdas, absurd and extended
lambdas, `let`, record expressions and updates, dot/as/absurd patterns, named
and instance arguments, with, rewrite, where blocks, irrefutable lambda binder
patterns, and layout-delimited `do` blocks with ordinary and pattern binds,
`where` alternatives of a bind, `let` statements, and sequencing. A
parenthesized `i = i0` is a cubical face constraint; the checker refuses it
until interval types exist. Floating-point literals such as `0.0`, `overlap`
instance fields, and `unfolding` declarations also parse, and the checker
refuses them.

Instance arguments and binders accept both `{{ … }}` and `⦃ … ⦄`. The
concrete tree retains written `@0` and `@erased` annotations for syntax
consumers. The checker reports unsupported erasure when it encounters one.
An inline `with` item keeps its pattern, arrow token, and scrutinee.
Adjacent inline items share one coverage problem during elaboration.

The parser rejects explicit braces within `do` blocks. Idiom brackets accept
`⦇ … ⦈` and the adjacent ASCII `(| … |)`, without alternatives. Other forms
that report a syntax error include `unquoteDecl data` and modality annotations
other than erasure. Reflection keywords, `unquoteDecl`, `unquoteDef`, and
`macro` blocks parse; the checker refuses them. Nesting depth and node count
are bounded.

Under `--html-syntax`, `html⟦ … ⟧` is an atom whose `Html` node holds one
markup node: an element with its tag, attributes and children, a fragment
`<>…</>`, text, an `{e}` splice of an ordinary expression, or an element or
fragment in braces. An attribute holds a string, a braced value, or nothing.
Markup has no layout, so its tokens belong to it whatever their column. The
parser drops text that JSX reads as empty. It reports a mismatched closing
tag at its name, an element or fragment left open at its opening token, and
an empty splice or more than one root node at the token concerned. The elaborator desugars
the node next to idiom brackets.

The safe models prove the layout column rule and the packed cursor entry round
trip (`cursor.agda`), that splitting lines into layout items loses no line
(`parse.agda`, `items-lossless`), that consecutive `using` or `hiding` lists
join (`directives.agda`), and small span and erasure-annotation laws
(`concrete.agda`). `grammar.agda` is checked Agda that uses the parsed forms.
None is a proof that the OxCaml parser implements Agda's grammar. Executable
cases exercise the parser and check the behavior of supported forms.
