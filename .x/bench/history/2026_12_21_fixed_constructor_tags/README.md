# Retain free fields after matching a constructor tag

In Graded Type Theory, Sigma/Weak now reaches the substitution
at 133:41 after the result constructor at 132:17. The remaining
implicit argument keeps the module pending. The smaller example
matches four equalities before constructing a relation indexed
by two products. Both the overloaded and unique constructors
now work. A mismatched index, an incorrect field and a hole
failed as in Agda 2.8.0 with double checking. Lint and 1,950
native cases passed.

The [eight runs](controls.tsv) compare f10608a55 with this change on
Equality's Function-universe in the reference evaluator, one job,
compact diagnostics. Both builds checked 1,495 definitions. Mean
user CPU rose from 2.850 to 2.885 s and maximum RSS rose from
277,004,288 to 278,528,000 bytes.
