# Read unassigned option defaults without scanning switch names

Option access in checking already has the flag. Use exhaustive matching
on that flag for its default. Keep the spelling and order of the switches
in the command-line parser. There is only one source for the default of
each flag, and a new flag requires a new branch.

Compared all 61 defaults and switch spellings. The options suite passed
14 cases and the import comparison passed 3,000 judgments against pinned
Agda. The [measurements](../bench/history/2026_12_15_option_defaults/README.md)
show fewer retired instructions on all four workloads. User time increased
on the largest workload. Keep the change for the bounded lookup and
measured reduction in work. Revisit elapsed time under an isolated load.
