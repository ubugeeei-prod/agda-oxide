# Retain the free fields after two consecutive index splits

The original weak sum introduction proof in Graded Type Theory
now reaches 132:17. The hidden family at 130:28 is solved, but
an implicit argument of the result constructor remains unresolved.
Keep the module pending. Two reproductions ending in a further
equality split passed both the release checker and Agda 2.8.0
with double checking. A wrong result type and a hole failed with
both. Lint and 1,948 native cases passed.

The [eight runs](controls.tsv) compare 3dd2cfb31 with this change
on Equality's Function-universe.agda in the reference evaluator
with one job and compact diagnostics. Both builds checked 1,495
definitions. Mean user CPU went from 3.300 to 3.2925 s and maximum
RSS from 276,873,216 to 277,348,352 bytes.
