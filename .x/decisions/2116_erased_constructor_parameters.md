# 2134. Preserve erasure when inferring constructor and record parameters

Agda Core's `Syntax.Strengthening` first stopped at `TVar`. Its omitted
constructor parameter was checked at run time even though the supplied
scope was declared `@0`. The first repair revealed another failure at
a nested projection, where a proof field inherited the enclosing
record's run-time mode.

Use the constructor telescope to check written parameters and to
create obligations for omitted ones. When adopting record fields from
a core solution, enter compile-time mode at an erased field and carry
it through that subtree. Preserve the obligations of previously typed
metavariables. Siblings retain their own binder modes.

Agda 2.8.0 with `--no-libraries --double-check` agrees on the reduced
examples for written and inferred erased parameters and a nested
record field. It also rejects mismatched parameters, mismatched field
types, an unsolved index, and an erased source used to supply a run-time
record field. The checker remains stricter on a separate variant with
a datatype parameter lacking an explicit erasure annotation.

[Equivalent control and original root](../bench/history/2026_12_16_erased_constructor_parameters/README.md)
