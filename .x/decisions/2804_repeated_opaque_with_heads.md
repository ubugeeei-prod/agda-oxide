# 2804. Recognize repeated heads under opaque with clauses

An unrelated copattern in Cubical Mini's `Order/Constructions/Minmax`
was enough to stop the file under warning errors. The checker had
left the bars of `min-ap` and `max-ap` unclassified inside an opaque
block. Both definitions split twice and repeat their original head.

Run the signed clause scan in opaque bodies with pragma recognition
disabled. A nested clause with an identical left side and only
identifier arguments can keep the original prefix through more than
one with-pattern. Retain the arity condition for copatterns. Rewrites
and unrecognized heads keep the conservative warning check.

The warning regression repeats a plain head and then changes it to
a projection. Only the former clears the bars. The warning trigger,
declaration warning and declaration suites passed, including the mutual
and sealing differential checks.

[Package and timing evidence](../bench/history/2026_12_19_cubical_mini_minmax/README.md)
