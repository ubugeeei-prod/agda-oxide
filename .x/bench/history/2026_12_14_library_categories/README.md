# Categories and pointed maps

The [previous 1,539 paths](../2026_12_14_library_maps/current.txt)
and [34 new paths](additions.tsv) bring the cumulative lower bound
to [1,573 of 9,424 files](current.txt) (16.69%) across 47 projects.
Agda-unimath alone accounts for 696 of 3,071 files. The additions
include `category-theory.categories` (44 definitions) and
`structured-types.pointed-homotopies` (68).

We used ag2o700, SHA-256
`1465aab9e8c658aa3263dd942728daa74ae8d8ce270cecad6b0e9a50f461e403`.
The pinned agda-unimath revision was
`6ccc9c784201eb7c07f0cdc4eb646d20c5d36817`.
Run each path in additions.tsv separately from the repository root.

```sh
ag2o check --jobs 1 --diagnostics compact --include .x/fixtures/git/agda_unimath/src FILE
```

We prioritized files that appear to import only previously checked
modules and have many importers of their own. The graph guides
selection. Inclusion requires a direct check of the original source
and imports with exit status zero, matching path and definition count.
At most two processes ran concurrently. Each used the reference
evaluator with default limits and a 30-second timeout. This is a
cumulative count of distinct accepted inputs across builds.
