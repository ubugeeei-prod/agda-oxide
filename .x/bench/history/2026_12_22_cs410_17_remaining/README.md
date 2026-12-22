# CS410-17 remaining modules

The [inventory](../2026_12_22_type_topology_binary_systems_index/README.md)
leaves 16 unchecked roots in CS410-17 at
`ecf7c3bbe9b468eb72578d05c7dd4dfa913dce44`.
The [results](results.tsv) give process exit codes and the first error
per root. An upstream exit of zero can include warnings. The error
paths are relative to the project. Agda reports only a position
for the ambiguity in exercises/Ex2.agda.

Use an export of the pinned Git tree for Agda 2.8.0 and the matching
fixture checkout for release ag2o at `cc1337859`. Compare the source
bytes for each root. From the export run the following command for
each file in table order, beginning with no generated interfaces.

```sh
rtk proxy agda --no-libraries -i exercises -i lectures -i nowyoutry "$root"
```

From the repository root run the following with each of `reference`,
`cached`, `native` and `projection`. Compare the combined standard
output and error byte for byte within each group of four.

```sh
dir=.x/fixtures/git/cs410_17
rtk proxy ag2o check --jobs 1 --eval-mode "$mode" --diagnostics compact \
  --include "$dir/exercises" --include "$dir/lectures" \
  --include "$dir/nowyoutry" "$dir/$root"
```

See the [decision](../../../decisions/3567_cs410_17_remaining.md) for
the treatment of exercise holes and universe options.
