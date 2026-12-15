# Read constructor binders only for omitted copattern fields

Field clauses have already been grouped by projection when
Copatterns.plan examines the record constructor. The constructor
binders tell us whether to run instance search or invoke a tactic
for an omission. Instantiating the full telescope just to read
this information can compute expensive dependent types even
when the source supplies every clause.

Skip the walk if every group is populated. For partial records
retain the same constructor traversal and declaration order.
Consult the instance flag directly when supplying evidence and
carry the tactic flag only with the remaining omissions. Check
each field against its projection applied to the definition as
before. Missing ordinary fields still need the empty-domain check.

The [copattern tests](../../agda-oxide/semantics/elab/clauses/copatterns_test.ml)
include a supplied instance overriding a different default, the
implicit default, a missing ordinary field and an ill-typed instance.

## Cost on AbGroup.Base

On Apple Silicon with the pinned compiler, run
`/usr/bin/time -lp ag2o check --jobs 1 --include ROOT --diagnostics compact ROOT/Cubical/Algebra/AbGroup/Base.agda`
on f92da774 in reference mode. Compare 1b78c4c3 and that tree
with the supplied-field change in the order below. All four runs
produced byte-identical output for 260 definitions. Other library
checks ran concurrently. Instructions fell by 3.6% and peak RSS by
about 10% on both pairs. The second pair took longer after the
change. These measurements do not establish a wall time improvement.

| Pair | Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| 1 | Baseline | 29.20 | 28.27 | 2,262,630,400 | 263,453,061,604 |
| 1 | Changed | 28.59 | 26.73 | 2,040,414,208 | 253,902,683,674 |
| 2 | Changed | 28.18 | 26.71 | 2,039,824,384 | 253,907,284,545 |
| 2 | Baseline | 25.22 | 24.85 | 2,261,729,280 | 263,365,798,355 |
