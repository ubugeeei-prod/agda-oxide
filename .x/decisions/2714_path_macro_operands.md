# 2714. Written endpoints in a path proof macro

A composition operator can receive its relation from an instance.
In a three-operand path chain, check the explicit start and let the
suffix constrain the middle point before running the proof macro.
Try only the instance with the relation as a direct argument.

Reading the entire solved goal back from its value can erase calls
inside an endpoint. Apply the solved relation to two fresh variables.
For a PathP result, substitute the checked operands into that syntax.
Require conversion to the actual goal before reflecting it. Check
the macro result normally.

Agda 2.8.0 and the release agree on a macro inspecting a marked
endpoint. Both reject a proof about false instead of true. The
[package check](../bench/history/2026_12_19_cubical_mini_marker/README.md)
exercises markers under lambdas in both directions. Nested chains
in Data.Nat.Solver still encounter a withheld term at line 46.
