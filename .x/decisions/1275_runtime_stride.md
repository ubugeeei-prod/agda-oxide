# Read an invariant stride from the arguments of a recursive helper

[Constant strides](1266_constant_strides.md) require a separate source
expression for every step size. A fixed argument of the same helper
can supply the step without adding a register to the loop state. Accept
either order of builtin addition. The caller can compute the step, and
the value may be zero. Keep the two-predecessor restriction unchanged.

During discovery, look for the second variable as a bare argument of
the same saturated call, outside the decreasing position. Inspect at
most 63 argument nodes per lookup, only for variable addition. A bare
argument is a candidate until the ordinary traversal verifies it. On
that pass the changing argument has its own restored register. Require
it together with the candidate's operand, and recheck every bare argument
against its own position. Even when the caller supplies the same input
to both positions, the moving value and its stride are distinct in the
loop. Reject self addition, changing strides, and calls that disagree
on the update.

Use the same checked terminal product and sum as for a constant. Keep
a zero operand distinct from an absent update. The
[RuntimeStride proof](../../agda-oxide/semantics/jit/runtime/nat_jit.agda) covers either
order, zero strides, the two setup guards, and the bound on every live
product. The [mixed model](1269_mixed_strides.md) reconstructs independent
slots, including shared strides. These models assume the admitted slot
mapping and do not verify the compiler or generated machine code.

Agda 2.8.0 with safe double checking and the four Ag2O evaluation modes
checked 535 definitions. All rejected mutations that replaced zero by
one, advanced the stride itself, dropped the terminal sum guard or used
one extra step in the product bound. The [measurements](../bench/history/2026_12_14_runtime_stride/README.md)
include CLI, linked executable and C object checks.
