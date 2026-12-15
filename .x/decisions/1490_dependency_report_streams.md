# Preserve the dependency report's output stream

On macOS, `dune describe external-lib-deps` may rebuild its rule generator
and emit a linker diagnostic. Parsing the merged streams caused `./x check`
to reject a valid report with `more than one value at byte 0`.

Use the verifier's stdout capture for the Dune report, as for Cargo's
metadata. Keep the diagnostic in the retained stderr log and preserve the
command exit status and the existing report checks.

A wrapper that emits a diagnostic on stderr before running the pinned Dune
reproduces the parse error with the old verifier. The updated dependency
audit accepts the same report and retains the diagnostic. The verifier
tests, formatting, and lint pass.
