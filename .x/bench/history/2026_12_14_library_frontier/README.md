# Library dependency checks

The [previous 1,383 paths](../2026_12_13_library_inputs/current.txt)
and [19 new checks](additions.tsv) give [1,402 distinct files](current.txt)
of 9,424 across the 47 additional projects (14.88%). This is a
cumulative lower bound. The project revisions and source inventory
match the [manifest](../../../fixtures/manifest.json). All 47 local
project HEADs matched the pinned revisions.

We used ag2o677 with executable SHA-256
`316054f2da9983ec30bb94ea419e4aeb264a2b47492441db1ab3cee492e581cc`.
Each new file returned exit code zero and a definition count in a
separate process. The selected files came from previously rejected
modules and modules whose dependencies had recently passed. Paths
in the dependency graph guide selection only. We count a module only
after checking its original file and imports.

Run `ag2o check --jobs 1 --diagnostics compact` with one `--include`
argument per manifest include directory in the listed order,
followed by the file in additions.tsv. The reference evaluator
used default limits with at most two processes in this search.
These checks measure acceptance by Ag₂O. They do not establish
equivalence with upstream Agda.
