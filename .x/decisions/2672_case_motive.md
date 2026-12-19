# Compare a written case motive before checking the branches

The expected type of a three-argument eliminator can resolve an
overloaded constructor in the result family. Opening the final
pattern lambda first specialises the family's metavariable to each
constructor. This loses the equation at the neutral scrutinee.

For three explicit arguments with a written lambda in the second
position and a clause lambda in the third, apply the prefix using
ordinary argument checking. Pass the last argument to the existing
application planner with the instantiated type. The planner compares
independent results before opening the branches. This change never
chooses a constructor by the types of its arguments alone.

Agda 2.8.0 and the release checker now agree on a case with two
constructors named con and identical argument heads. They accept a
local variable or an applied postulate as scrutinee and reject the
constant true. A forward declaration still needs its body to decide
whether the application remains neutral. See the [measurements](../bench/history/2026_12_19_case_motive/README.md).
