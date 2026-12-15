# Keep wide natural loops within the native emission budget

A checked countdown can carry a 62-field record and a decreasing natural.
The portable plan admits eight such calls in sequence. Before this change,
four calls failed the native bridge's shape check and eight calls exceeded
the command buffer. The plans spend the same shared fuel on both backends.

Reuse a loop result field's SSA value for a copy encoded as an index sum
with zero. Within an emitted block, reuse the zero test and selection mask
when successive splits test the same SSA value. Select an identical pair of
values directly, and select between a value and zero with one bitwise and.
Share the block's existing constants when reading plan operands. These
changes retain the failure flags, fuel checks and command limits.

The regression checks the portable plan, native JIT and AOT object for all
eight loops. The linked executable and JIT both return the original input
through 512. Input 513 exhausts the shared fuel and rejects the entire
batch with exit status 3. Agda 2.8.0 checks the expected values by reflexivity
on the small inputs. The [emission comparison](../bench/history/2026_12_15_native_wide_loops/README.md)
records the change in generated Cranelift work.
