# 2299. Match editor tests to the implementations they exercise

The workspace audit on ee3e74aaf stopped before the proofs because
case_split.ml lacked its corresponding test file. The command tests
were all registered in interaction_test.ml. Keep that executable and
its registration order, assigning commands, case splitting and goal
history to their own matching test modules.

The same audit requires tests for forms and synth. Check fresh names
in goal introductions and the distinct proposal limit at zero, one
and two candidates through the existing public entry points.

The release interaction trace matched byte for byte for all 17 cases.
The LSP, prover and goal suites passed 180 cases including the two new
ones. Scoped formatting and the workspace line check passed. The lint
rule for the generated infoview_assets.ml still requests a nonexistent
proof, separately from the authored source inventory.
