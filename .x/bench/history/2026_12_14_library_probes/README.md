# Checks across the additional projects

From the [previous 1,450 files](../2026_12_14_library_dependencies/current.txt),
[another 19 agda-unimath modules](additions.tsv) bring the cumulative
lower bound to [**1,469 of 9,424**](current.txt) (15.59%).
Each new file passed a separate invocation with its original imports.

The [search log](probes.tsv) records 457 distinct attempts on ag2o677
since the [1,383-path inventory](../2026_12_13_library_inputs/current.txt).
We probed each of the 43 projects with outstanding sources. The other
four projects already had every file checked, covering all 21 paths
in stlc_to_cps, learn_you_an_agda, books and system_f_omega.
This targeted search prioritizes earlier shared failures and files
whose imports had already passed. It is not a full replay.

| Result on ag2o677 | Count |
| --- | ---: |
| Checked | 83 |
| Rejected | 364 |
| Checking limit | 1 |
| 30 s timeout | 9 |

The totals include 64 checks already counted in earlier increments.
Only the new rows appear in additions.tsv. Some failed paths have
since passed on different builds. See the [integer alias](../2026_12_14_integer_alias/README.md)
and [iterated function](../2026_12_14_instance_lambda/README.md) changes.

Use the [ag2o677 binary and per-file command](../2026_12_14_library_frontier/README.md).
The include paths are those in the pinned manifest. Inputs were
unchanged. One or two checks ran concurrently, each with one worker.
Neither timeout nor resource exhaustion counts as a verdict on the
source's validity.
