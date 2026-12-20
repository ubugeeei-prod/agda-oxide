# 2891. Keep computed transports visible during call sharing

After [sharing structure paths](2887_cubical_path_calls.md), both
Combinatorics and Quiver.Reachability exhausted the step budget in
their common import Data.Fin.LehmerCode. Checking the import in its
own process reproduced the regression. Computing the example
permutation opens a transport inside several inverse equivalences.
A trace showed the evaluator attaching calls to that transport
and to successive pairs returned by the inverses.

Keep the shared result in the declaration table. Attach its original
application only to an applied neutral definition other than primitive
transport. Consumers of a lambda, constructor or transport can then
work directly with the computed value. A short neutral application
still bounds free variables for the structure path comparison.
The test checks both the visible result and physical reuse, including
the transport and lambda cases in each evaluator.

Restricting sharing to comparisons lost the structure path check.
Leaving just transports exposed or just lambdas and constructors
exposed still exhausted the permutation budget. How often do other retained
calls duplicate work in concrete reductions? See the
[measurements](../bench/history/2026_12_20_cubical_computed_transport/README.md).
