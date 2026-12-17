# Restrict with expressions to applications of atoms

At Cedille's pinned revision Agda 2.8.0 rejects bohm-out.agda at
202:27, the lambda after the bind operator. After elaborating mutual
aliases, Ag2O incorrectly accepted the file. Exclude it from coverage.

The pinned parser's WithExprs production uses Application3 for every
item, including the last. Read atoms at this boundary. Keep ordinary
expressions inside parentheses and leave rewrite, using and ordinary
right-hand sides on their original grammar. Preserve cursor depth and
charge nodes through the existing parser.

On a standalone function, Agda and Ag2O reject an unparenthesized
lambda after an applied name at 7:14 and accept the parenthesized
form. The [parser cases](../../agda-oxide/syntax/parse/parse_test.ml)
also cover a second item, a let, an arrow and an ordinary right-hand
side. The syntax suite passed 122 cases.
