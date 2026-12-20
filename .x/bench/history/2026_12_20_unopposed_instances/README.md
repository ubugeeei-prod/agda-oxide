# Skip unused instance comparisons

The [change](../../../decisions/2895_unopposed_instances.md) avoids a second traversal of an instance whose
unselected field grows a tree under lambdas. With the test's depth
raised from 10 to 14, the minimum passing CLI step budget fell from
65,665 to 32,897 (release builds, binary search with `--max-steps`).
Agda 2.8.0 accepted the depth 10 source with double checking. Lint and
777 focused cases passed.

[Controls](controls.tsv) alternate 74c8b70f0 (A) and this change (B)
on the pinned cubical_mini Data.Fin.Computational.Closure file, release
builds, reference evaluator and one job. Both checked 45 definitions.
Mean user time rose from 3.33 to 3.37 seconds, peak RSS from 183,943,168
to 184,172,544 bytes under concurrent load. No package speedup is inferred.
A sample of logrel_mltt Completeness moved from candidate capture to
renaming in the final equation. No new file is counted here.
