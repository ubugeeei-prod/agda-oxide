# Compile exhaustive natural cases with paired value and overflow selection

Extend the [unary runtime](1160_runtime_naturals.md) to checked zero and
successor patterns in the entry and in earlier first-order helpers.
For example, one `ag2o run --nat 0,1,3 sample.agda` preparation can
now dispatch to three leaves of a nested successor pattern.

Read each checked case tree in source argument order. Bind arguments
as they become available, keeping the newest at index zero. A split
slot counts from the oldest binding. Append its predecessor only on
the successor side, before binding later arguments. A checked alias
can copy an existing register. Require the admitted natural datatype,
exact zero and unary successor branches and no index refinements.
Reject unsupported terms and recursive calls in either arm. Both
arms and their nested calls consume the same 256-visit allowance,
including a statically unreachable arm. The existing bridge limits
and checked scalar admission still apply.

Use disjoint register numbers across blocks. The portable evaluator
enters one arm. The native compiler emits both into a single block
using total integer operations. This keeps the existing Cranelift
bridge free of control transfers. Form an all-bits mask from the
zero comparison and use `y XOR (mask AND (x XOR y))` to select the
zero result x or the successor result y. Select the overflow flag
with the same mask. Start both arms with the incoming failure flag
so that an earlier overflow cannot disappear. A failure confined
to the other arm cannot affect the selected result. This strategy
would need reconsideration for trapping instructions or effects.

The [Agda model](../../agda-oxide/semantics/jit/runtime/nat_jit.agda) proves that
selecting both fields of the collected traces produces the outcome
of running the chosen trace with the correct predecessor and incoming
flag. Agda 2.8.0 with double checking and ag2o in safe mode checked
the proof. The model assumes guard outcomes and abstracts word
selection. The JIT and CLI tests exercise native and portable results,
nested binding order, selected and discarded overflows, prior failure,
the visit boundary, unsupported leaves and atomic batch failure.

[Measurements](../bench/history/2026_12_14_natural_cases/README.md)
show a benefit from reusing compiled cases. Single calls remain much
cheaper on the portable evaluator. Native preparation and the existing
straight-line control cost more in these runs. How best to select a
backend for small batches remains open.
