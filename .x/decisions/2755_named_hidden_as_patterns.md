# 2755. Recognize a named hidden as-pattern in a clause

A named implicit argument in a clause can bind the whole matched value,
as in `{xs = xs@(_ ∷ _)}`. Use the parsed named argument to identify
the outer parenthesized as-pattern. Its separator is not a misplaced
attribute. Leave dot expressions, underscores and other undecided
positions to the existing warning check.

Agda 2.8.0 and Ag2O check the reduced Nat example with warnings as
errors. Native warning tests check the exact token for both excluded
positions. See the [package control](../bench/history/2026_12_19_cubical_mini_inductive_all/README.md).
