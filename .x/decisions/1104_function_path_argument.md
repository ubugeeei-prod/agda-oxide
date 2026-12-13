# Infer a function-valued path under a fresh argument

When both sides apply a path at the penultimate variable to the newest
variable, remove the common final application. Require the original
path solver to check both endpoints. Replay the entire applied equation
without assigning anything else. Roll back on failure.

The positive example, a captured variable and a repeated argument agreed
with Agda 2.8.0 in all four modes. This takes Cubical HITs.Colimit.Base
past line 100. Checking the constructor at line 110 requires separate
support for an ordinary argument after an interval.
See the [combined control](../bench/history/2026_12_13_cardinality/combined.csv).
