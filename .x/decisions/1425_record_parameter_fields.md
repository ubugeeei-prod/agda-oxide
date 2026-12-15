# Fix implicit record fields before generalizing a constructor

In [Substitution](https://github.com/graded-type-theory/graded-type-theory/blob/fbe73619ae020bee2ca5caabf97903d1eef5df7d/Definition/Typed/Decidable/Internal/Substitution.agda#L202)
the hidden Constants parameter of a constructor result has already
expanded into a record. Generalizing the open fields independently
makes it impossible to recover the enclosing parameter. At line 285
one field is inherited from a variable and others are ordinary holes.

Extend the existing dependency check to a defined record with eta.
Require an inherited dependency and reject the shortcut if an open
field is shared with a written variable, including a variable expanded
to a record. Try the complete parameter equation with rollback. Keep
the ordinary datatype result check after generalization.

The [tests](../../agda-oxide/semantics/elab/datatypes/datatypes_test.ml)
include the explicit parameter and a different written record. The
latter prevents a false acceptance seen in the first prototype.
[Replay](../bench/history/2026_12_15_record_parameter_fields/README.md)
reaches a separate pattern lambda at line 1171. This change alone
does not add a package root.
