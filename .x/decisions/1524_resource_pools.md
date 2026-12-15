# Replay a resource pool's loan log

Append [Borrowing and returning items](../../web/playground/examples/12_concurrency_and_resources/resource_pools.agda)
to Concurrency and resources so existing menu numbers stay stable.
The pool counts interchangeable items. Tracking individual borrowers
would require a separate ownership model.

Borrowing when nothing is free and returning when nothing is on loan
produce distinct errors. The conservation proof covers every successful
prefix. The split-log proof shows that processing any suffix from the
previous outcome agrees with replaying the whole log. In particular,
later events preserve the first failure.

Agda 2.8.0 with `--no-libraries` and all four Ag2O evaluator modes
accepted the module. Each mode used the browser's 1,000,000-step limit.
Both checkers rejected two scratch changes. Forgetting to count a loan
broke conservation. Restarting an exhausted pool broke the split-log law.

The JavaScript and Wasm fixture compares the loan log and three reports
with the evaluator. The same log succeeds with two items and exhausts
a pool of one. A return before the first loan produces the other error.
All four values agreed in both backends without a Wasm trap. The native
playground checks, catalogue tests and Chromium menu tests passed.
