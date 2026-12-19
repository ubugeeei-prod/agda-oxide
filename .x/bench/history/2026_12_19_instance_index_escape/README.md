# Instance comparisons under nested binders

Two [ABBA sequences](controls.tsv) compare the production code at
`7781997a2` (A) with the [index escape check](../../../decisions/2671_abstract_family_index.md)
(B). Fresh release processes checked Cubical Mini Data.Nat.Path with
the manifest root, reference evaluation, one worker, compact diagnostics
and default limits. All eight runs checked ten definitions. Mean user
time rose from 1.508 to 1.543 seconds and maximum RSS from 129,368,064
to 130,760,704 bytes. Other package checks ran concurrently.

Data.Reflection.Instances.Discrete now resolves the ambiguity at 37:7.
The constructor at 427:30 is still ambiguous. No coverage is credited
for this intermediate result.
