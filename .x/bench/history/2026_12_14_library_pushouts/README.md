# Large precategories and pushouts

[29 successful checks](additions.tsv) extend the [previous 1,879 paths](../2026_12_14_library_finite_types/current.txt)
to [1,908 of 9,424 files](current.txt) across 47 projects (20.25%).
The agda-unimath total is 1,031 of 3,071 files.

Each check used an unmodified root and imports in agda-unimath at
`6ccc9c784201eb7c07f0cdc4eb646d20c5d36817`. For each path FILE in
the table run the following command in a fresh process.

```sh
ag2o check --jobs 1 --diagnostics compact --include .x/fixtures/git/agda_unimath/src FILE
```

The reference executable corresponding to `05dc8cf4` has SHA-256
`2798effe7ad264794b707ecf76ecf1c46c57964b3e4d0946c69f5ba9f6a8a511`.
All checks used default limits. We first verified the three modules
in the [rigid level comparison](../2026_12_14_rigid_levels/README.md),
then `universal-property-pushouts` and `pushouts` with the
[pruned map change](../2026_12_14_pruned_map_arguments/README.md).
Of 27 direct importers selected by their dependency lists, 24 passed.
The remaining three stopped at the following locations.

| Module | Line | Diagnostic |
| --- | ---: | --- |
| synthetic-homotopy-theory.rewriting-pushouts | 95 | Type mismatch |
| category-theory.isomorphisms-in-large-precategories | 261 | Type mismatch |
| orthogonal-factorization-systems.connected-maps-at-subuniverses | 443 | Unsolved implicit argument |

An independent check of `elementary-number-theory.addition-integers`
stopped at a local pair pattern in `set-theory.countable-sets` at 576:17.
None of these four failures contribute to the count.
