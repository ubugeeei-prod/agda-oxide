# Preserve equality domains for operator macros

The pinned release compiler and Agda 2.8.0 with double checking agree
on four positive and seven negative probes across the four evaluators.
They exercise the original goal, variable order, nested operands, an
incorrect result and reversed endpoints with the same normal form.
The nested occurrence still refuses to expose the surrounding target.
The checker reports withheld syntax there while Agda reaches the
macro's own error. Lint and 1,405 named cases passed, including the
reflection differential check.

The pinned `Tactic.Rewrite.Tests` now checks the dependent operator at
19.8. At 51.8 the named equality exposes both endpoints, but `quoteTC`
still lacks the syntax of an inferred family application. This file
remains outside the successful set.

[Two ABBA runs](controls.tsv) compare the release before this change
(A, `20231d4d7`) and after (B) on the pinned `Tactic.Rewrite` with
one reference job and compact diagnostics. Both checked 105 definitions.
Mean user time rose from 5.095 to 5.315 s (+4.3%) under concurrent
load. Peak RSS rose from 344,473,600 to 344,686,592 bytes.
