# Keep the last diagnostic in a test status update

The status observer skipped the first partial line in an 8 KiB tail.
If the final diagnostic occupied the entire window, the observer
printed only the exit status. The launcher regression reproduced this
with 4,500 lambdas and a final detail, with and without a newline.

Read one fixed window at the observed file size. Prefer complete lines
when available. Otherwise keep the suffix starting at a UTF-8 boundary
and mark the omitted prefix. This also bounds a status query while the
worker is still writing. The wait command still streams the complete log.
The new test checks valid UTF-8, the retained detail, a bounded response
and exit 37. The 22 launcher tests and four entry tests passed.
