# Compare copied closure bodies in retained call arguments

Circle.Induction compares proofs built by separate evaluations. A
retained call can have the same arguments on both sides even when
the syntax of a lambda has been copied. Requiring physical identity
here can trigger conversion of the entire proof.

Reuse the structural body comparison after a local solution, under
its existing inference, capture and rewriting guards. Share 1,024
steps between the spine, the code (depth 64) and the environments.
Check all the captures even after a cached match on code. Keep the
256-step limit elsewhere. A failed probe leaves ordinary conversion
in charge.

A diagnostic run with broader bounded retry queries measured one
identity comparison at level nine with 16,162 metas. It used
11,421,496 steps with the old probe, 2,593,856 with just the larger
limit, 948,263 with copied bodies and 1,014,892 at twice that limit.
These are exploratory measurements of one equation. They do not
establish coverage of the module.

All 421 focused cases passed. The new case checks the scope of the
probe, changed code and captures, and the exact stopping point in all
four evaluators. The cost of reading back later solutions remains open.
The release run of Circle.Induction stopped at the external memory
limit. The incremental workspace check passed 9,264 native cases and
474 safe specifications.

See the [control measurements](../bench/history/2026_12_22_copied_call_arguments/README.md).
