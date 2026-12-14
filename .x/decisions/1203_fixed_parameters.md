# Keep invariant arguments outside the recursion loop

A unary entry can call a helper whose exponent decreases while the
base stays fixed. The [unary fold](1193_primitive_recursion.md) already
has the three necessary registers. Keep the other operands in the
setup block so a large invariant argument list does not enlarge the
loop tuple. Evaluate each initial argument even if the base case
ignores it. Any failure during setup still reaches the caller.

Recognize one exhaustive natural split. Bind the parameters up to
that split in source order. In the successor arm insert the predecessor
before binding later parameters. The original counter denotes zero
in the seed and the successor of the index in the step. Allow aliases
of these operands. A recursive application can reuse the previous
answer only if its arguments are variables naming the exact expected
operands, with the predecessor at the split position. Check every
occurrence. Reject changes, missing arguments and recursive seeds.
Keep direct tail calls on their existing path for changing accumulators.

The [Agda model](../../agda-oxide/semantics/jit/runtime/nat_jit.agda) establishes the
binder order and specializes the earlier preservation and short-fuel
laws to fixed parameters. It assumes the supplied step and seed.
[Unit tests](../../agda-oxide/semantics/jit/runtime/nat_jit_test.ml) exercise every
counter position, changes to invariant operands, setup overflow and
the recursion limit. [CLI tests](../../agda-oxide/bin/agx_test.ml)
also exercise linked code and the C ABI.
[Measurements](../bench/history/2026_12_14_fixed_parameters/README.md)
include the extra preparation cost. Supporting nested case splits or
changing non-tail parameters would need a separate state model.
