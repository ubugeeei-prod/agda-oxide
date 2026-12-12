# Check multiple packages in one corpus run

The standard library and Cubical share a frequent measurement cycle.
A single fixture used to replace every earlier selection on the same
command line. That could silently omit the first package. Checking the
whole corpus also runs unrelated checks with many long timeouts.

Validate every name before collecting. Preserve the default full run
and filter the manifest in order for explicit selections. Repetitions
do not double-count a package. Keep the existing input checks, output
digests, deadlines and incomplete exit status for the combined run.

The collector tests cover order, repetition and an unknown first name.
A local run selecting agda2hs, agda and agda2hs produced two row files
and 139 outcomes (103 plus 36). Which other packages belong in a
frequent run remains open. Keep the five-package snapshot separate.
