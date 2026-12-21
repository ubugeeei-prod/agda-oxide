# 3138. Preserve a dependent tail after an equality copies a parameter

The first equality in a nested pair can copy an outer parameter
into the middle field while the final field remains independent.
Use the existing parameter and projection checks at depth two
to pass this remaining field to a fresh typed meta. Keep the
original dependency checks on its solution.

Can the overloaded pair constructor in a typed local definition
be resolved without admitting data matches in local bindings? See the
[measurements](../bench/history/2026_12_21_copied_parameter_tail/README.md).
