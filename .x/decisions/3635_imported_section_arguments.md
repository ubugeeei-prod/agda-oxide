# Keep arguments from separately loaded modules

List.All.Recursive imports List. The qualifier test alone treated List
as an enclosing module. Quoting a call to List.foldr omitted one
parameter and unquoting supplied two. Its equality implementation
then occupied the explicit folding function position.

Check the recorded section identity when the qualifier matches.
A separate file has already finished elaborating and its section
is absent from the caller's stack. Open sections register on exit.
Keep the existing handling of anonymous siblings and shadowing.

With Agda 2.8.0 double checking and all four release modes, quoting
Parent.get n in Parent.Child retains the argument, replaying get 3
returns 3, and an application missing the required argument fails.
The previous build accepted the empty spine at Nat. A nested section
in the same file still omits the enclosing argument. The focused
suites passed. Equality's parametrised and propositional tactic files
checked 280 and 236 definitions in reference mode.

List/All/Recursive now checks all 1,150 definitions in reference
mode. The workspace check passed 8,820 tests and 476 safe
specifications. The added missing-argument assertion passed the
incremental check. The first Function-universe comparison used
0.9% more CPU, the repeat used 0.8% less. Can this also unblock
Nat/Wrapper, which imports List/All/Recursive?

See the [control measurements](../bench/history/2026_12_23_imported_section_arguments/README.md).
