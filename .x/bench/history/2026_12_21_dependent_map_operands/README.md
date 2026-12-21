# Infer a dependent map from its pair argument

The [reference ABBA runs](controls.tsv) compare a release at
`c15d3820a` (A) to that release with all four quotient group
changes (B). These cover paired copattern signatures, dependent
map operands, pruning and closed solution stores. The comparison
measures the combination. Both runs used one job, default
checker limits and `OCAMLRUNPARAM=o=35` for garbage collection.

An explicitly typed dependent map checked 10 definitions.
Mean retired instructions changed from 175,998,397 to 175,372,883
and peak RSS from 17,973,248 to 17,989,632 bytes. Three untyped
map variants now pass. Wrong and missing arguments still fail.
The explicitly named domain and codomain variant remains a false
rejection, including on the baseline.

The combined candidate passed 1,642 named cases. With all four
changes on `6832c090b`, lint and 2,453 named cases passed.
