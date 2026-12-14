# S-expressions

Read S-expressions as Dune writes them: bare atoms, quoted atoms with
backslash escapes, parenthesized groups, and `;` comments to the end of a
line. `parse` reads exactly one value and `parse_many` every value of a file.

The reader is a loop with an explicit stack of the groups that are still open,
so the nesting depth of the input never becomes the depth of the call stack.
Depth and the number of values are bounded; reaching a bound raises
`Resource_exhausted`, distinct from `Error`, which carries the byte offset of
malformed input. An unclosed group is reported at its opening parenthesis.

The safe model is the same loop over a token list. It proves that a written
sequence of values is read back unchanged, in any state and before any
further input, and that a group left open or closed once too often is
refused. With the depth and value limits, the loop only refuses: it ends as
the unbounded loop does or with `Resource_exhausted`. The limits are exact: a
written sequence is read back when its nesting and count fit and is exhausted,
never malformed, when either goes past. The quoted-atom scanner reads every
byte string back from a form that escapes only quotes and backslashes, stops
at the closing quote, and refuses a missing quote or a final backslash.
Splitting text into tokens, bare atoms, and comments are covered by the named
cases.
