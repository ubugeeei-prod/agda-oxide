# Keep termination checks with the rules they exercise

After 718491359 and b891f247d, keep the sized pattern checks
with domain tracking and the projection cases with eliminations.
Separate the cases for finding calls, replacing instances and
mutual components. Register each group in its original place.

The release termination suite passed, including all 16 component
and 15 branch cases and the two differential cases. No changes
to package counts.
