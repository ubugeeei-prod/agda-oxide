# Rank function instances with a pending carrier universe

In Cubical Mini's `Meta.Inductive`, a local method and a general
function instance both match. Comparing the types leaves a join
of universe levels pending. For a class taking a level, a relevant
carrier in that universe and an index, the matched carrier already
determines its universe when cumulativity is off.

For cubical search with local evidence and an overridable candidate,
allow overlap ranking if every waiting trial added exactly the
equation between the two function carrier levels. Keep the ordinary
specificity test. Do not treat a waiting trial as solved or retain its
assignments. Commit rechecks the selected type and its obligations.
Exclude backtracking, rewriting and operand capture.

Agda 2.8.0 and the revised checker accept the reduced eliminator.
Both reject two competing locals and a missing overlap annotation.
All four modes checked the pinned module and the Meta and Nat exports.
Under concurrent load the substitution control took 30 ms more mean
user CPU and the fibration peak grew by 1,277,952 bytes.

See the [control measurements](../bench/history/2026_12_19_function_carrier_overlap/README.md).
