# 2816. Infer a section with one explicit hole before its path

The argument in `cong (_ ·_) (dist _ _)` needs a function domain.
Waiting for the second argument to reveal that domain leaves the
endpoints of the distribution law open. For a trailing section with
just one written hole, let a resolved operator supply the type if
its explicit arguments precede any required instance. Keep the existing
delay when the operator itself still needs an instance or a name choice.

The regression uses a method of a record inside a dependent pair.
Agda 2.8.0 and the checker accept the inferred arguments and reject
the reversed arguments. The underlying [sibling comparison](1032_nested_eta_fields.md)
remains unchanged. The separate leading section in IsomorphismTheorems
still fails. See the
[control](../bench/history/2026_12_20_quotient_group_sections/README.md).
