# 2740. Recover record predicate sorts during generalization

Cubical Mini's Power.Base generalizes two variables at a predicate alias.
Its reduced codomain is a record of propositions. Treating this as an
unknown sort makes CantGeneralizeOverSorts fatal under the package flags.

Extend the predicate check for a defined, unindexed record with two
parameters. The first argument must be the rigid level from the alias
application. Instantiate the checked record signature on both arguments
and require a universe with no remaining metas. Keep other codomains
on the existing path. More general parameter arrangements remain open.

Agda 2.8.0 and the release checker accept a carrier identity through this
alias, reject returning the index as the carrier, and reject an omitted
predicate type under fatal warnings. The declaration tests exercise all
three cases. See the [package run and control](../bench/history/2026_12_19_cubical_mini_power/README.md).
