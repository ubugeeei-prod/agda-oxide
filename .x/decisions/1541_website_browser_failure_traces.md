# Retain Website browser traces on failure

The [playground heading failure](1538_playground_gutter_measurement.md)
disappeared on rerun. The Website job ran Playwright without tracing and
uploaded only the assembled Pages site on success. That left no browser
snapshot from the failed measurement.

Run the same browser suite in its own step with `--trace retain-on-failure`.
Upload `web/test-results/` for 30 days only when that step fails. The
artifact name includes the commit and run attempt. A failed build or browser
installation skips the test step. A failed test still blocks Pages packaging
and deployment. Local Playwright settings, browser projects, retries and
timeouts stay unchanged.

An isolated page used a fixed 11-pixel gap against a 12-pixel expectation
in Chromium and emulated iPhone WebKit. With Playwright 1.65.2, plain
`pnpm test` left error context and no trace. The Website command exited 1
and retained two valid trace archives containing the observed gap, DOM
snapshots and failed assertions. The two passing controls left no traces.
Restoring the gap gave four passes and only `.last-run.json` remained.
This exercise verifies evidence capture independently of the Monaco race.

Open a downloaded trace from `web/` with
`pnpm exec playwright show-trace <path-to-trace.zip>`. A failure before
Playwright starts tracing can still require the job log.
