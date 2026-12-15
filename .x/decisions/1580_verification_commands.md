# Match verification commands to the evidence they produce

After [background native tests](1570_background_native_tests.md), a successful
Unix launch can precede a failed test. Recommend `./x test --foreground` for
scripts and `./x test --wait ID` to retrieve a particular run's result.
Keep the optional status check separate from the launch and wait example.
Its running status of 3 would stop a shell using `set -e`.

At `dfdf8b07c`, all 21 launcher cases passed. The tests cover a running
worker and a successful launch whose mock native command exits 37. Both
observers return 37 after completion. The CI verification jobs already
use synchronous `check --full --no-cache` and `oracle`.

The dashboard needs a separate full check. The command plans and the
verifier's `All` branch confirm that `./x check --full` writes the
`.tools/check_logs/verification.json` consumed by `./x dashboard`.
An incremental check can leave a missing or stale report.
