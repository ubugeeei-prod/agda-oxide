# 1266. Advance recursive parameters by constant strides

Generalize [successor updates](1256_advancing.md) in the shared unary
[JIT and AOT lowering](../../agda-oxide/semantics/jit/runtime/nat_jit.ml). Each updated
argument can add a positive representable literal on either side of the
checked builtin addition, or wrap its own variable in successors. Infer
strides at the first saturated self application, under a separate copy
of the remaining visit budget. Allocate a table only if an argument
advances. Zero denotes an unchanged variable. Recheck the same binders
and numeric strides at every use, spending the ordinary visit budget.

The input still descends by one. Reject a different variable, a
computed step, a changed stride or a change to a parameter of the
two-predecessor loop. Checking the head first prevents unrelated
literals in an enclosing helper from becoming strides.

For each updated argument a and stride d, compute n*d and a+n*d on
the active path before running the seed. Either can overflow even when
the seed ignores a. A prior suspended calculation retains priority.
Reconstruct a+n*d−(k+1)*d on each live step without new loop slots.
Skip multiplication by one. The terminal bound covers each live
product and the difference cannot borrow.

The [Strided model](../../agda-oxide/semantics/jit/runtime/nat_jit.agda) proves these
bounds, reconstruction, agreement with the source recurrence and
success and exhaustion costs for one changing parameter without
nested calls. Reversed specializes it to stride one. Agda 2.8.0 with
`--safe --without-K --no-libraries --double-check` and four Ag2O modes
checked 418 definitions. They rejected four mutations to scaling,
source advancement, overflow and positivity. Machine code refinement
and composition of multiple updates remain open.

[Benchmarks](../bench/history/2026_12_14_strides/README.md) record the
preparation cost and CLI and C host evidence.
