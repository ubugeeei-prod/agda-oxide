# Scan the module header once

Only a pragma, `open` or `import` can start a leading declaration.
`module` always stops that list, whether it starts a header, alias or
malformed declaration. Use the leading token as the loop condition.
`Cursor.raw_kind` already returns `Lex.End` at EOF. Leave the bracket-aware
lookahead to `parse`, which decides whether the leading declarations belong
to a header's preamble or to the body of a headerless file.

## Checks against 33a648287

Count iterations inside `header_follows` in separate instrumented builds.
For `open import A` followed by a module with 1,000 parameters, the old
parser visited 10,004 positions and the new parser visited 5,002. For
`module M where` the counts fell from four to two. A truncated module after
an import still reported `expected module where` at token 16 after seven
visits instead of fourteen.

Extend the [name parser comparison](1512_unqualified_declaration_names.md)
with 2,880 combinations of six leading sequences, twelve module starts,
five separators and eight endings. Both parsers accepted 2,650 inputs
and rejected 7,030. The serialized source bytes, token kinds and locations,
lexical diagnostics, and concrete syntax or exact parser diagnostic matched
byte for byte. Focused tests cover an equals sign inside a telescope,
the same leading imports before an alias, and a missing `where` at EOF.

## Parser cost

Run uninstrumented native builds on an Apple M5 Pro with OxCaml 5.4.0-ox9.
Scan each input once per process and reuse its token owner for every call
to `Parse.parse`. Each pair alternates the starting executable. After eight
warmups and a full major collection, measure process CPU seconds per batch
and allocated bytes per parse. Both builds retained their tokens and agreed
on the serialized preamble, header and body for each workload.

- Short uses an OPTIONS safe pragma, `open import A`, `module M (X : Set) where`
  and `f = x` on separate lines. Run 100,000 parses.
- Long omits the pragma and repeats the parameter 1,000 times. Run 400 parses.
- Imports repeats `open import A` 1,000 times before `module M where` and
  `f = x`. Run 400 parses.
- Plain has just `f : Set₁` and `f = Set`. Run 100,000 parses.

| Pair | Short before | After | Long before | After | Imports before | After | Plain before | After |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 0.151372 | 0.135057 | 0.171363 | 0.158447 | 0.108936 | 0.102023 | 0.078398 | 0.080105 |
| 2 | 0.146987 | 0.137297 | 0.173628 | 0.158634 | 0.107776 | 0.102714 | 0.078978 | 0.078581 |
| 3 | 0.145354 | 0.134738 | 0.172862 | 0.159992 | 0.109021 | 0.101837 | 0.078226 | 0.078106 |
| 4 | 0.143343 | 0.136364 | 0.170325 | 0.158259 | 0.108339 | 0.102310 | 0.078670 | 0.080302 |
| 5 | 0.144187 | 0.135233 | 0.174330 | 0.159419 | 0.107958 | 0.106009 | 0.079261 | 0.075614 |
| 6 | 0.149528 | 0.135604 | 0.170248 | 0.164709 | 0.109496 | 0.101861 | 0.076326 | 0.076822 |
| 7 | 0.147990 | 0.135688 | 0.174245 | 0.160452 | 0.108109 | 0.103261 | 0.080047 | 0.079094 |

Median CPU time fell by 7.7% on Short, 7.8% on Long and 5.6% on Imports.
Plain differed by 0.1% with changes in both directions. Allocation stayed
at 1,592, 540,976, 212,760 and 1,000 bytes per parse respectively.
These samples measure parsing already scanned tokens. They do not measure
end-to-end type checking.
