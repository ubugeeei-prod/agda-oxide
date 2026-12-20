# 2943. Keep binary text primitives stuck on a neutral first argument

Agda observes the first nonliteral input of binary text primitives.
When the first input is a variable, solving the second cannot turn
append into a literal. Keeping that application rigid lets conversion
compare two occurrences with the same neutral first argument. A literal
first argument still lets a hole in the second block evaluation.

Test the blocker and unchanged readback on string append, string equality
and character equality. Reduced append and string equality examples agree
with Agda 2.8.0 with double checking, including rejection with the hole
first or after a literal. Lint and 1,215 named cases passed. Could other
binary primitives need the same order of observation? See the
[measurements](../bench/history/2026_12_21_text_blockers/README.md).
