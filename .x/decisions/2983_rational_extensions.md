# 2983. Collect dependencies of completed calls under lossy inference

Rationals.Extension exceeded the step budget while reading back
postponed equations. Use the completed-prefix check during lossy
inference as well. Inspect only the arguments of a stable earlier
call if they cannot reach an open meta or a later definition.
Allow up to 32,768 visits in the lossy probe, charged every 64.
This is a local cutoff for switching to full readback. Keep the
global step budget and the 4,096-visit unique inference cutoff.

Tests cover retained and discarded dependencies, later calls, the
cutoff and exhaustion. Capture, rewriting and speculative solutions
keep their existing paths. Can a smaller probe cover all rational
extensions without increasing work on other calls? See the
[measurements](../bench/history/2026_12_21_rational_extensions/README.md).
