# Leave the server room to refuse a thread

The [arm64 run on 78fdad54e](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/51296959442/job/158462748788)
reported a fatal out-of-memory error and a connection reset during
the thread refusal test. Capping address space at the current mapping
can also prevent the runtime from handling the failure. Counting pages
as 4096 bytes depends on the kernel configuration.

Read VmSize in KiB and allow one more MiB for the running process.
The test still expects 33 consecutive HTTP 503 replies followed by
a live event stream once the limit is lifted. A new thread with a stack
small enough to fit would fail that test. Production limits are unchanged.

The release suite passed all four cases on macOS. A separate OxCaml
probe parsed a tab-separated VmSize line. Only Linux exercises the
live limit, so the arm64 job is the remaining check.
