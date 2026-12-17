# 2368. Infer a path in a composed transport

In `subst P (solve R) ∘ f` the hidden index of the consumer shares the
producer's domain. The producer tells us where to start, while the
expected result tells us where to finish. Checking the consumer eagerly
left one or both endpoints unknown when the macro normalised its goal.

Use the existing domain comparison and final operand check for a
consumer with a direct macro argument. Delay that consumer until the
result has been compared. With a dependent composition the equation
for the output family can still be stuck on an application of the
producer. Before reflecting a path, give such postponed equations the
same settlement as at the end of a declaration. A trial with only the
deferred pass still stopped at line 220. Keep the trial, capture and
rewriting guards and preserve the single instance pass when there are
no postponed equations. The tactic and the checking of its output
are unchanged.

The new test failed before the change. In a standalone safe Cubical
module, Agda 2.8.0 and all four Ag2O modes accepted prefix and infix
composition. Changing the producer endpoint or the expected endpoint
from zero to one failed in both checkers. All modes accepted the prefix
case at 10,066 steps per module and reported Resource at 10,065.

On the unmodified Cubical checkout at f92da774, OrderedCommRing.Properties
passed the compositions at lines 220 and 223. The binary transport at
line 240 still blocked reflection. No new module is counted here.

The release checks passed 3,161 named cases. [Process measurements](../bench/history/2026_12_17_cubical_composition/README.md)
include the slower wall times on both workloads.
