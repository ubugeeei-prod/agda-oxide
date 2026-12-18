# Distinguish forced arguments from changes of projection syntax

For a function identified by its signature and applied to plain variables
in its with-clause, there is no parent projection to change from prefix
to postfix or vice versa. Recognize repeated clause heads with the same
explicit arity. A child can make a hidden argument explicit or refine a
variable to a dot pattern. Leave rewrites, changed heads, additional
projections and nested with-clauses to their existing checks.

Agda 2.8.0 and the checker accept two simultaneous views under warning
errors and reject a dot pattern claiming a successor at zero. Tests also
keep both directions of a projection syntax change undecided.

[Measurements](../bench/history/2026_12_19_forced_with_arguments/README.md)
include Data.Fin.Operations. The inductive representation of Fin has a
separate erased index and a missing copattern that needs an empty split.
