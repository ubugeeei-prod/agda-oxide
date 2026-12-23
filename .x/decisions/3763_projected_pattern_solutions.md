# Recognize local field projections inside solved arguments

The proof of the sign homomorphism in agda-unimath binds a pair
as `(f , s)`. Both local names come after the function under test.
The call scan reached `f` inside a solved argument and repeatedly
unfolded the surrounding proof. On d2d2fc1b7, the standalone reference
check crossed a 3,200,000 KiB external RSS guard. The process ended
without a verdict at 3,507,585,024 bytes maximum RSS.

Reuse the branch check for local field functions in solved arguments
during bounded lossy clause inspection. Exclude group members before
recognizing a chain of canonical projections of the last parameter.
The function and fields must be unsealed and the fields earlier than
the group. Inspect every supplied argument for calls. A different
body, a possible call or an incomplete scan still needs inspection.
Keep the syntax probe and the kernel budgets unchanged.

The changed release checked the same 47 definitions in reference mode
using 68.46 seconds of user CPU and 1,293,746,176 bytes maximum RSS.
Both runs used one job, compact diagnostics, the manifest include root,
default budgets and `OCAMLRUNPARAM=o=25` with backtraces also enabled
for the baseline. Other package checks ran concurrently.

All 108 termination cases passed. Direct checks of the new pair example
in all four modes and Agda 2.8.0 agreed on descent through n and rejected
both the original input and an unrelated projected field. A separate
test exercises a group call inside the receiver. Whether the same
optimization helps other inference modes remains open.

See the [control measurements](../bench/history/2026_12_23_projected_pattern_solutions/README.md).
