# 1167. Share closed natural calls between portable execution and AOT

Move the first-order natural program from Lower_entry to Scalar.Make.
Admission checks every reachable branch and specialization follows known
magnitudes under the two 256-visit bounds of [1159](1159_natural_calls.md).
A backend callback receives the operands and the code for one call. AOT
supplies native block parameters and emits the direct call. The portable
interpreter supplies the concrete arguments and returns the checked result.
The `agx-jit` library has no dependency on Cranelift.

Retain direct evaluation of constant arithmetic in the portable interpreter.
Only an unsupported shape retries with full admission. Overflow and resource
failures are final. No partial code or mutable builder is reused across
attempts. A module with active rewrites always uses the full pass so each
reachable definition can be checked against its rules. The mere presence
of an unrelated rewrite does not forbid a calculation.

## Checks

- The portable command now returns 3 for `copy 3` and 24 for the nested
  accumulator and square example from 1159. Its AOT object stayed identical
  at 808 bytes. Both commands stop at the visit limit for `copy 1000000`
  and the failed object command writes no bytes.
- Differential tests cover nondecreasing recursion and budget exhaustion.
  Portable tests also cover an unreachable postulate, discarded overflow
  and active rules on the successor constructor or an unrelated function.
- The [scalar specification](../../agda-oxide/semantics/scalar/scalar.agda)
  proves strict decrease for a predecessor. The native tests check the
  interpreter and lowering independently of that arithmetic lemma.

## Cost of the portable path

Apple arm64, pinned OxCaml, five process samples per variant in alternating
order. Each run checks one module in reference mode, warms 500 calls, then
measures `Jit.run` on the same checked entry with `Sys.time` and
`Gc.allocated_bytes`. Each iteration verifies the result. Values below are
median CPU nanoseconds and allocated bytes per call.

| Input | Calls | Before | Always build a call tree | Selected |
| --- | ---: | ---: | ---: | ---: |
| 6 × 7 | 300,000 | 315.8 / 248 | 367.0 / 720 | 330.4 / 248 |
| 254 earlier aliases | 20,000 | 7149.8 / 6344 | 9511.0 / 12816 | 7263.2 / 6344 |
| triangle 8 9 | 50,000 | rejected | 2126.7 / 5920 | 2356.2 / 6064 |

The selected path retains previous allocations for the existing workloads.
Their median CPU times rose by 4.6% and 1.6%. The recursive example pays
for an unsuccessful direct attempt before full admission. Checking rewrite
rules separately at every alias took 9364 ns in an earlier five-sample run,
so the no-rules check runs once per portable entry.
