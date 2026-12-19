# Recheck motive dependencies after opening postponed lambdas

For the con case at Data.Reflection.Instances.Discrete 427:30, the
nested declaration initially held one postponed lambda and no equations.
Opening it exposed three overloaded constructors and eight equations.
The result family depended on the pending patterns-discrete definition.
Checking for that dependency before opening the lambda missed it.

Move the [pending motive test](2673_pending_case_motive.md) to the
metavariable checks. Run it after forcing the lambdas for a nested
function body that has an enclosing owner and no earlier signature
ranges due. The enclosing definition still owns the entire nested range.
The outer test and group completion before termination are unchanged.
Use one range predicate for constructor, defaulting and instance checks.
A complete instance search still includes obligations outside that range.

The existing split and constant forward-declaration tests still pass.
A nested case under a box constructor also agrees with Agda 2.8.0
under erasure and erased cubical mode. Splitting on the supplied list
checks and a constant function leaves an ambiguous constructor.
The [package](../bench/history/2026_12_19_cubical_mini_reflection/README.md)
supplies the delayed-lambda regression. The release head, definition,
metavariable, elaboration, clause, declaration, pattern and instance
suites passed. Motives blocked on a different family remain outside
this check.
