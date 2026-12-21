# Check the store before retrying a large map solution

The [reference ABBA runs](controls.tsv) compare a release at
`c15d3820a` (A) to that release with all four quotient group
changes (B). These cover paired copattern signatures, dependent
map operands, pruning and closed solution stores. The comparison
measures the combination. Both runs used one job, default
checker limits and `OCAMLRUNPARAM=o=35` for garbage collection.

The pinned foundation/automorphisms.lagda.md control checked
20 definitions. Mean user time rose from 1.495 to 1.520 s and
mean retired instructions from 12,172,043,691 to 12,235,377,024.
Peak RSS changed from 133,824,512 to 134,070,272 bytes.

The baseline exhausted the checking budget for quotient-groups.
The combined build checked its 72 definitions in four modes.
The reference runs had different outcomes and do not measure
an equal-work speedup.

The combined candidate passed 1,642 named cases. With all four
changes on `6832c090b`, lint and 2,453 named cases passed.
