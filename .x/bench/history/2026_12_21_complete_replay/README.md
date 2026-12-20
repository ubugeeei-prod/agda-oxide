# Replay the complete packages after the retained-call changes

The [replay](verified.tsv) accounts for **1,937 of 1,937** files from
all **16** previously complete projects in the [52-project inventory](../2026_12_21_discarded_arguments/projects.tsv).
Every project digest matches the [previous replay](../2026_12_20_completed_packages/verified.tsv).
This [regression check](../../../decisions/2935_complete_replay.md)
contributes zero additional files.

The release build used OxCaml 5.4.0+ox and source revision
`c3ceed30a867ff85ff2faa41f68416b03001c969`. Its executable SHA-256 was
`ace766c7ec157c1c679959b82da9f23c539b6b5aedf2632ff7d786787862a233`.
Run `ag2o check` in reference mode with the pinned include roots,
ordinary library resolution and unchanged resource limits. Use two
jobs and ordered groups of at most 1,024 files. Check each file of
standard_library_classes and mech_type_theories individually with one
job. The standard library batches contain 1,024 and 163 files.
An initial one-job standard library batch exhausted the source byte
budget and contributes no results.

For each of the 340 successful invocations, retain all checked lines
including the path and definition count. Hash their concatenated UTF-8
bytes with LF endings in inventory order, separately for each project.
The last three columns are summed elapsed seconds, summed user CPU
seconds and maximum process RSS in bytes. Concurrent work affected the
timings. Later commits require their own checks.
