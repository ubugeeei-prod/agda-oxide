# Meet opposite level bounds with a local atom

The composition in book.17-univalence leaves two inferred universes
and the local level in the same maximum. The [three-atom
rule](1090_reflected_level_bounds.md) used to require three flexible
atoms. A bare local level can occupy one position too. If two atoms
both equal this same maximum, they must agree. Keep the ordered spine
and scope checks, the unguarded equation requirement and the limit of
32 pending equations. Keep the remaining bound on the third atom.

The new conversion case checks that one bound alone solves nothing,
the second determines one level and the third still needs evidence.
The existing changed-atom and guarded controls also passed. The pinned
chapter now checks 246 definitions, up from an unsolved level at line
316. Agda 2.8.0 also accepts a diagnostic copy with the permission for
unsolved metas removed. Its optional double check fails earlier in
book.09-equivalences at line 1013. Further chapters need separate checks.

See the [control measurements](../bench/history/2026_12_18_local_level_triples/README.md).
