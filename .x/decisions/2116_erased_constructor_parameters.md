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

## Keep inferred record indices and compare instance families

In `Syntax.Substitute`, the type of `substBranch` uses a record index
first by name and then by inference. Its projections were waiting on
the instance receiver. Retry pending signature equations when there
are generalized variables, before expanding records into field metas.
This preserves the index's binder name and its erasure annotation.
A reduced signature passes with or without a named pattern. Agda and
Ag2O reject a missing binder name, a wrong result type and a run-time
reference to the erased argument.

At `substTop`, the global instances of `Substitute` remained candidates
despite a rigid result constraint. A trial under a fresh index `i`
can leave `M xs i = D ...`, where `D` is a defined datatype, when an
existing equation says `M xs a = t ...` for a rigid variable `t`.
Instantiating `i` with the outer variable `a` would require these
heads to agree. Reject this candidate only with the same variable
spine, at matching depth, outside guards, rewriting and operand capture.
Charge traversal to the existing step budget.

The reduced case selects the local instance for a variable family,
and still selects a global instance for its concrete family. Two
competing local instances, a missing local instance and a mismatched
codomain all fail in Agda 2.8.0 and Ag2O. For the missing instance,
Agda reports unequal result types and Ag2O reports no instance.

[Equivalent controls and original roots](../bench/history/2026_12_16_erased_constructor_parameters/README.md)
