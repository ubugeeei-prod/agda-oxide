# 2146. Compare path boundaries at the endpoint type

In Kitcat's `Core.Kan`, the path from an extension's center to a point
uses the empty system in the center and a constant system in the path.
At the zero endpoint both systems inhabit `Partial i0 A`. Their bodies
need agree only on the empty face. An untyped comparison of arguments
to `primSubOut` lost that information.

Attempt ordinary conversion first. On mismatch restore assignments,
new metavariables and postponed equations while retaining the cost
of the failed attempt. Compare the checked values at the result type
refined to the endpoint, using the refined context for variable
domains. Existing typed spine comparison then restricts each partial
argument to its own face. Keep the other endpoint and the remaining
arguments subject to the same checks.

Agda 2.8.0 with `--no-libraries --double-check` and Ag2O agree on a
constant system varying off the face, reject replacing the extension
function at zero and reject changing the point at one. A separate
reduction writing `λ ()` directly in the path signature still leaves an
unsolved implicit argument in Ag2O. That reduction remains rejected.

[Fixture boundary and equivalent control](../bench/history/2026_12_16_kan_boundaries/README.md)
