# Resolve explicit pattern aliases in clause scope

In Cubical Mini's Data.Reflection.Term the pattern `t@(pi …)`
is a parsed clause argument. Classifying its at sign as a potential
attribute blocked the module under warning errors. Mark the separator
of a direct alias of a parenthesized argument in the parsed left side.
Keep other unclassified at signs visible to the warning scan.

Agda 2.8.0's ConcreteToAbstract translation of AsP checks the alias
against constructor and pattern synonym names. When it shadows one,
warn at the alias and process only the inner pattern. Otherwise the
alias still binds the entire scrutinee. The previous checker could
silently change the result of a clause when warnings were nonfatal.

Agda and the regression agree on a natural successor alias and both
shadowing cases. A synonym for zero continues to denote zero on the
right side, even when matching a successor. Warning errors reject both
shadowing cases. The patterns, warning triggers, declarations and
definitions suites passed, including their differential checks.

[Package evidence and controls](../bench/history/2026_12_19_explicit_pattern_aliases/README.md)
