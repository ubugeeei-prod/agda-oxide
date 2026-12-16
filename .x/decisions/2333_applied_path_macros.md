# 2333. Let the next path determine an applied macro's goal

The left operand in `solve R ∙ q` is a mixfix application. In
`(solve R) ∙ q`, the same macro is inside a parenthesized leaf. Only
the leaf waited for the other operands on c9c0981df. The unparenthesized
macro inspected an unresolved middle endpoint and failed in both
CommRing.FGIdeal and Fast.Int.Divisibility.

Use the existing scheduling rule for a written application with a macro
head and a path domain. Exclude syntax binders and supplied checkers. The
remaining operands can then constrain the shared endpoint before reflection.
The planner still checks the whole macro application and builds the call
in source order. Macro lookup retains its local shadowing check.

The new test failed with a withheld reflection before this change. On the
reduced example Agda 2.8.0 and all four release modes accept both spellings
and reject the wrong starting point. The minimum passing per-module limit is
10,066 steps for both spellings. At 10,065 the Reflection import exhausts
its budget. The forced core, elaboration and upstream fixture aliases passed
3,107 cases in 698 reports. See the [package checks and performance
controls](../bench/history/2026_12_17_cubical_path_macros/README.md).

This covers direct application heads. Nested uses inside other expressions
can still need their own constraints.
