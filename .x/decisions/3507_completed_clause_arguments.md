# 3507. Bound termination scans of completed applications

In HoTT-Intro, the inferred family of a dependent projection
can contain a large proof. The same arguments recur in the
final consumer of that proof. Reading each solved application
back in full during component discovery duplicates this work.

Use the existing bounded clause scan for ordinary unique
inference with call retention off when the head is a completed
definition and the application has five through 32 arguments.
Five includes the universe-polymorphic projection. The upper
limit bounds the extra head walk. The component boundary is
still the earlier of the first member and completed globals.

The scan follows solutions and still checks any possible
reference to the group. When the probe runs out, inspect
the solved application in full. Preserve instance traversal
and the size-change check on cyclic components.

Which later chapters can now complete with their original
dependencies? See the
[measurements](../bench/history/2026_12_22_completed_clause_arguments/README.md).
