# 2812. Retry proof macros that block on applied relations

In `right $ inspect ∙ p` the chosen composition instance can depend
on the result of the outer application. A macro can distinguish
a meta from a known relation. Comparing that result before running
every nested macro incorrectly accepted an explicit error.

For a bare proof operand with a flexible target, follow at most 64
initial TC operations under a reversible checkpoint. Withhold the
applied spine. Require a block on the relation itself or an open
endpoint created by the tactic and used in its path comparison.
Roll back the comparison, holes and pending obligations. Keep the
operand context for ordinary checking when the relation becomes
known. Unresolved constraints still fail.

With two composition instances, Agda 2.8.0 and Ag2O accept the
blocking variant. Agda reports the explicit error in the other
variant and Ag2O refuses the withheld reflection. See the
[control](../bench/history/2026_12_19_blocked_relations/README.md).
