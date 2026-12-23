# Keep all admitted infoview clients alive during the refusal test

The [x64 check on 1d8849c0b](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/51282622700/job/158414788311)
failed the HTTP 503 assertion. The 32 silent clients used to fill
the server can reach its ten-second request timeout before the test
finishes resetting 500 more connections. A later client then finds
a vacant slot. The CI log alone does not tell us which refusal failed.

Use event streams and wait for each hello before counting that socket
as admitted. Keep both refusal assertions, the reset count and the
Linux descriptor comparison. No server limit or timeout changes.

Against the release server at 4b6449eb4, inserting a twelve-second
pause before the second refusal reproduced the assertion on macOS.
With the same pause, all three cases passed using streams. Removing
the pause and rerunning the suite also passed. The Linux descriptor
check still needs the hosted run.
