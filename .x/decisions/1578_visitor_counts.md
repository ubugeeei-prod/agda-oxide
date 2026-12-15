# Merge visitor counts after a disconnect

The playground covers atomic updates to shared state. Two museum gates
can also count arrivals while disconnected. Append
[Offline visitor counts](../../web/playground/examples/12_concurrency_and_resources/visitor_counts.agda)
as 12.04 in Concurrency and resources. All 113 earlier menu entries keep
their paths, titles and numbers.

Each gate owns one cumulative count for the day. Adding the two reported
totals would count earlier arrivals twice. Taking the larger total would
lose one gate's progress. Keeping the higher count for each gate gives
14 arrivals from reports of 8 north and 4 south, and 5 north and 6 south.

The proofs cover exchanging the operands, merging independent increases
from a common snapshot and repeating a delivery. They assume one writer
per counter and no resets. A new day would need a separate tally.

Agda 2.8.0 with `--no-libraries` and all four Ag2O evaluator modes checked
the safe module. Each Ag2O run used the playground's 1,000,000-step limit.
In separate copies, both checkers rejected keeping only the first report
and double counting the common part of two readings. Replacing a stale
report with an update to 7 south also broke the example's equality,
since the new total is 15.

JavaScript and Wasm agreed with the evaluator on both reports, the merged
snapshot and three totals. No Wasm call trapped. The catalogue and budget
tests passed, and Chromium opened 12.04 from the menu and checked it
without diagnostics.
