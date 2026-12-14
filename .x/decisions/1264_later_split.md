# Wait for a later split and distinguish a local delimiter

The pinned [Text.Lex](https://github.com/UlfNorell/agda-prelude/blob/4230566d3ae229b6a00258587651ac7bfd38d088/src/Text/Lex.agda#L37)
needs two independent elaboration decisions. Agda 2.8.0 accepts the file
and its importer in Club with double checking enabled.

## Wait for the element type of a fold

The accumulator in `λ { n (d , _) → … }` binds a variable. The element
type can still be unknown when the unannotated local fold is inferred.
The enclosing use supplies it. Resolve the pattern arguments using the
same mixfix grammar as the split. Follow explicit variable and wildcard
binders with fresh rigid values. At the first later split on a flexible
domain, postpone the lambda through the existing obligation mechanism.

Stop at hidden binders, a non-function or a preceding split. This probe
does not assign types or perform a split. The existing final check still
forces the obligation, including coverage and checking of the body. A
local fold whose use cannot determine its element type remains an error.

## Distinguish local operands from delimiters

Line 44 contains `if then x then … else …`. The first `then` is a local
predicate and the second belongs to `if_then_else_`. Keep the local
reading first. When a multipart expression fails to parse, collect its
candidate delimiters using the same bounded traversal as for qualified
operators. Permit local occurrences of those spellings in the existing
search for alternative readings. The selection is by token identity so
other occurrences keep their binding. Constructor patterns retain their
own grammar. More than four dual tokens, multiple parses or zero parses
remain errors. Type checking still follows a unique parse.

[Measurements and controls](../bench/history/2026_12_14_later_split/README.md)
cover both changes. The examples do not establish support for arbitrary
dependent splits, inserted implicit binders or unbounded mixed notation.
Club's parser still reaches an unsupported termination pragma in a
different dependency.
