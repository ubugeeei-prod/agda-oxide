# 2751. Reflect candidates with hidden arguments

For a closed goal, compare global candidates with hidden arguments
in the instance checker's reversible bound trial. The query does not
commit the candidate or run its premises. Return the original global
without the temporary arguments, as in Agda 2.8.0's getInstanceCandidates
and tcGetInstances. Keep the direct conversion check for rigid results.
Refuse blocked comparisons, multiple matches and parameterized or
backtracking searches involving hidden arguments.

Agda and Ag2O select the bare successor witness at index one and the
constant witness at zero. Both reject a macro expecting the constant
witness at one. Data.Bool.Properties now reaches the separate inline
constructor check on the first use of witness!. See the
[control](../bench/history/2026_12_19_reflected_hidden_candidates/README.md).
