# Check repeated projection heads and record overrides

An explicit with-clause that repeats its parent head verbatim
preserves the parent's projection fixity. Compare the entire
written head and the number of with-patterns. Continue across
nested ellipses, which inherit their head. A changed projection
still needs a fixity decision. Test a nested split followed by
each spelling. Agda 2.8.0 accepts the repeated postfix spelling
and reports the mismatch for the prefix spelling.

In the same Boolean set implementation, a record takes fields
from an applied module and overrides one explicitly. Field
selection already consumes explicit entries before searching
module scopes. Rely on the existing checked index for duplicate
and unknown written fields. Visit module arguments during the
declaration warning pass. The oracle and release checker agree
on the override, duplicate and unknown-field cases under `-Werror`.

Warning triggers, declaration warnings, records, expressions and
elaboration passed. [Package runs and controls](../bench/history/2026_12_19_cubical_mini_boolean_sets/README.md)
cover both changes. Other changes in projection spelling remain
undecided.
