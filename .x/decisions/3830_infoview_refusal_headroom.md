# Allow the running server to collect during thread refusal

The [x64 check](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/51386448195/job/158771535785)
reported a fatal out-of-memory error followed by ECONNREFUSED at the
connection inside the 33-client loop. The [one MiB allowance](3762_infoview_thread_refusal_budget.md)
can still exhaust the process during the test. The next x64 run passed
unchanged, so this is intermittent.

Give the child four MiB above its initial VmSize for the runtime and
responses. If a new thread fits, the test still fails. Require every
503 and the event stream after lifting the limit. Keep production
resource handling unchanged.

All four release cases passed on macOS, which lacks the Linux
address-space injection. Both Linux CI jobs must exercise it. Check for
recurrence under load.
