# Retain completed calls in paired copattern signatures

The [reference ABBA runs](controls.tsv) compare a release at
`c15d3820a` (A) to that release with all four quotient group
changes (B). These cover paired copattern signatures, dependent
map operands, pruning and closed solution stores. The comparison
measures the combination. Both runs used one job, default
checker limits and `OCAMLRUNPARAM=o=35` for garbage collection.

A dependent pair of projections over a depth-13 binary tree
checked all 14 definitions. Mean user time changed from 0.1175
to 0.0650 s, retired instructions from 1,529,810,811 to
857,732,677 and peak RSS from 51,134,464 to 39,337,984 bytes.

The combined candidate passed 1,642 named cases. With all four
changes on `6832c090b`, lint and 2,453 named cases passed.
