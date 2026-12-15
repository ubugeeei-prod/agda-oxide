# Propagate datatype evidence through unary constructors

TypeTopology's `UF.TruncationLevels` compares `succ (succ −2)` with
the overloaded literal `0`. The outer constructor and the Decimal
instance each wait for the other to determine the datatype. The
[constructor operand check](2054_constructor_operand_trials.md) knew
the type of a bare constructor but stopped at the inner application.

For instance trials, follow a simple unary constructor application
when every visible candidate has exactly one explicit argument of its
own datatype and returns that datatype. Check that name resolution
respects local shadowing and the operator parser agrees with the
application. Charge each candidate to the existing work budget. If
the result could change datatype or the argument is unknown, keep the
existing uncertainty. The ordinary checker still resolves and checks
the original expression.

The colocated `heads.agda` proof computes distinct tags for the two
datatypes. Agda 2.8.0 with `--double-check` and all four Ag2O evaluators
check it and accept the isolated cases with two and three constructor
applications. All reject a wrong result, a second witness for the same
type and an ambiguity where one overload changes datatype. Native
tests pass 82 heads and 101 instance cases plus the two differential
suites.

[Original files and paired timings](../bench/history/2026_12_16_nested_unary_trials/README.md)
record the two gains. Extending this evidence to indexed constructors
with computed domains remains open.
