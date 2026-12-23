# Recheck shared fields against their own environments

The final declaration of `Categories.Diagram.End.Parameterized` asks
whether a solution with several function fields still depends on an
open meta. Shared syntax can make this question costly. Physical
identity of the syntax alone does not identify the captured values or
the number of variables in scope.

Give three functions one shared application tree. The final function
can use a shorter environment or capture a pending meta in the same
slot. Neither case may receive a closure certificate from the first
field. Solve the captured meta, check again, then retract its solution
and verify that no evidence escaped the walk.

All four evaluators exercise the case in the native metas suite. How
much of the dependency walk can be shared within one store snapshot?
