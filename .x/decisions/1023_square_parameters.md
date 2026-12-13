# Recover parameters beneath nested paths

A generated with-function can refer to a higher constructor before it
has received any fields. In AssocList.Properties, the target of θ at
line 197 mentions the recursor applied to the square constructor
`trunc`. The kernel looked through the expected function's binders
and one path. At that point it saw a second path and failed to recover
the datatype parameters.

Follow path families at fresh rigid coordinates until the constructor's
own datatype appears. Charge each step. Use the resulting parameters
only to instantiate the constructor type. Check supplied fields and
compare the complete remaining type with the original expectation.
Reversing the two sides of the expected square still fails.

The [measurements](../bench/history/2026_12_13_assoc_list/README.md)
include all five affected roots. Agda 2.8.0 with `--double-check`
and agx both accepted the minimal parameterized square passed to
a variable and rejected the reversed type. Running the positive
case on 06ba9ef8 reproduced the generated type error.
