# Preserve overloaded applications until the family is known

In Graded Type Theory, `stepᵗ₁` is a partially supplied pattern synonym
passed to a dependent function. When the constructor remains ambiguous,
eta expansion introduces callbacks for missing parameters. Those callbacks
cannot outlive the current check. Preserve the original synonym and
arguments for the pending constraint instead. Only do this for a function
type with an unknown result head. Still use the field count immediately
when it identifies one constructor, including a shorter overload.

An applied constructor at the head of a with-expression can similarly
learn its result from a clause. Opt in to the existing pending constructor
check for this scrutinee. Pass the option through parentheses, without
changing inference inside arbitrary nested arguments. Keep the final
resolution check, including when no clause ever uses the new binding.

Agda 2.8.0 with `--no-libraries --double-check` and the checker agreed
on five positive and six negative probes. The latter include an incorrect
target, excess arguments, a bad nested argument and an unresolved
scrutinee. The native suites for heads, expressions, synonyms, synonym
terms, auxiliary functions and abstraction passed 255 cases including
three differential checks.

See [originals and control](../bench/history/2026_12_15_overloaded_scrutinees/README.md).
Other sources of expected types for overloaded terms remain open.
