# 2131. Preserve overload and quantity information for partial constructors

Agda Core `Checkers.TypeCheck` uses `(_,_) t` under a map. Checking
the parenthesized name independently lost the arguments and expected
result that select the pair constructor. Peel parentheses around a bare
unqualified overloaded constructor in application head position. Keep
the ordinary lookup for shadowed names, non-constructors and grouped
applications.

An inferred solution in the same root contains a partially applied
`TProj`. Its datatype parameters determine the field domains, including
a nested record with an erased field. Against an expected function,
eta-expand a genuinely partial constructor under that binder until the
result reveals the parameters. Check all the fields using the existing
quantity checker. This preserves binder visibility and erasure, with
the usual step and recursion checks.

Agda 2.8.0 with `--no-libraries --double-check` and Ag2O agree on
both pair overloads, nested parentheses, partial constructors missing
one or two operands and an erased final binder. Both reject wrong
overload arguments, a remaining hole, an unexpected hidden binder,
a wrong domain, and using either a local or a global erased name in
a run-time field.

[Original roots and equivalent control](../bench/history/2026_12_16_partial_constructor_fields/README.md)
