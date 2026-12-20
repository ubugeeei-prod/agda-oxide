# Infer an independent family beside a mapped pair

In Graded Type Theory's `Nat-plus-infinity`, composing a pair section
with a dependent map leaves equations like
`?F x (x .fst , x .snd .fst) = ⊤`. The existing inverse excluded
bare variables used in the pair. Exclude a projected variable's whole
receiver as well. Require every projection to belong to a relevant
eta record. An application, missing projection or irrelevant field
still stops this inversion.

Apply the same rule to a zero universe level, which can occur in
the pair parameters. Keep the ordinary scope check, frozen meta
guard and equation retry. Do not infer a value of an arbitrary type.

Agda 2.8.0 with double checking and the release checker accept the
unit example and reject its ambiguous natural number variant. All
362 unification cases passed. The pinned file advances from line 1607
to a with-abstraction mismatch at line 1641. It earns no credit yet.

See the [control measurements](../bench/history/2026_12_20_mapped_pair_family/README.md).
