# Delay a nested face until the checked tree is available

The owned torus example first splits a pair and then its fields.
A line in one field can have a face whose reduction needs the later
split on the other field. Recognize higher inductive splits through
bindings and constructor branches when deciding whether to wait.

Keep the existing limits. Only the final transparent owner can wait.
Every remaining equation must be blocked by that owner, all goals
must be accounted for, and termination and positivity must succeed.
Discharge each equation by conversion after installation.

Agda 2.8.0 with --double-check and agx agree on chapter 45 cases
18, 19 and 21. The valid torus map passes, swapping the lines fails
at a face, and omitting the loop fails coverage. The full upstream
Torus.Base still fails at line 93.
See the [paired checks](../bench/history/2026_12_13_torus_face/README.md).
