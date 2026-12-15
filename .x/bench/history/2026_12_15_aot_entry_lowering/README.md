# One lowering for unary object emission

Compare `ce60bb23f` with [single lowering](../../../decisions/1552_single_aot_entry_lowering.md)
on an Apple M5 Pro with OxCaml 5.4.0+ox and Cranelift 0.134.0. Build both
executables with Dune's default profile. From the same working directory,
run `ag2o build object --nat --arena-bytes 4096 SOURCE` with each executable.
Capture the object on standard output.

Use the following inputs, each importing `Agda.Builtin.Nat` as `N`.

- `object_scalar` returns `N.suc n`.
- `object_boolean` returns false on zero and true on successors.
- `object_arena` builds the countdown list and sums it with the tail loops
  in [lists and other data](../../../../agda-oxide/jit/runtime/README.md#lists-and-other-data).
- `state62_loops8` uses the [eight wide loops](../../../../agda-oxide/jit/runtime/nat_jit_test.ml)
  from decision 1536.
- `object_large` defines 512 constants `def0` through `def511` with their
  indices as values, then returns `N._+_ n def511`.

Warm each executable six times per source. Collect 63 pairs per source,
rotating source order each round and alternating executable order within
the pair. Measure child user plus system CPU time and elapsed time for the
full process, including source checking and object emission. Compare every
object with the first baseline object byte for byte. The
[raw samples](samples.csv) retain both timings and the order of pairs.

| Program | Before CPU ms | After CPU ms | Paired CPU saving µs | 95% interval µs |
| --- | ---: | ---: | ---: | ---: |
| Scalar | 6.350 | 6.397 | −53 | −148 to 82 |
| Boolean | 6.412 | 6.404 | 5 | −52 to 80 |
| Countdown list | 6.937 | 6.937 | 67 | −50 to 124 |
| Eight wide loops | 8.409 | 8.320 | 156 | 57 to 221 |
| 512 definitions | 8.752 | 8.647 | 104 | 7 to 194 |

Use the median of the paired differences for the saving and an
order-statistic interval for its uncertainty. The scalar, Boolean and list
intervals include zero. Eight wide loops also save 190 µs of paired
elapsed time with a 58–295 µs interval.

Objects take 392, 400, 824, 1,112 and 392 bytes in table order. Both
compilers give identical CLIF and preserve the symbols `agx_entry_nat`
and `agx_entry_data`. The linked and JIT runs agree with the checked Agda
witnesses and on the fuel, arena and overflow boundaries.
