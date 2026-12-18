# Independent submodules in Calf

The [ABBA controls](controls.tsv) use release builds before and after
this change, checking Calf.agda (66 definitions). Across two groups
mean user CPU time went from 3.988 to 3.880 seconds and peak RSS
from 304,807,936 to 305,479,680 bytes. Other jobs ran concurrently.

All 38 previous Calf paths passed. Five report 33 fewer definitions
because the copy of Calf no longer specializes the independent
reasoning module at a cost monoid. These are Amortized.Core,
Decalf.Basic, Decalf.GlobalState, Sorting.Comparable and Sorting.Core.
Decalf.ProbabilisticChoice advances to line 81 and Decalf.Nondeterminism
to line 73. Neither counts yet. The module application, imports,
definition, generalization, declaration, expression and instance suites
passed on the combined tree including 02018d05e.
