# Suspend a case arm at a recursive call

The [sequential lowering](1225_sequential_calls.md) still bounds all
calls together. Traverse the entry's full case tree. Retain the steps
before each split separately from those in the selected arm. At a call,
wrap pending arm steps in their original tests from the inside out.
Keep every prefix before its own test and clear it once consumed.
A register records whether every enclosing test selected this call.
Guard the initial fold value too. The original split still selects the
final value when both arms have finished lowering.

Portable execution checks the register before reading any loop state.
Cranelift can speculate total integer operations. Mask the repeat and
body failure bits by the guard, retaining earlier errors and invalid
host inputs. A skipped stage returns zero to a dead slot, with the
header's entire remaining counter. No new edges or verifier rules are
needed. Recursion from within another loop remains unsupported.

The [Agda model](../../agda-oxide/semantics/jit/runtime/nat_jit.agda) proves that bypassing
an inactive stage preserves fuel and an independent continuation.
An active stage accounts for the available steps and its first failure
stops execution. Agda 2.8.0 with double checking and four Ag2O modes
accepted all 204 definitions. The proofs concern the model. Connecting
the emitted instructions to the model remains open.

Native and portable tests exercise skipped seeds, both header shapes,
nested arms, prior errors, multiple resumptions and static call limits.
Agda independently checked the seven mathematical values for the CLI
example. JIT, executable and C host tests distinguish the 4,097-step
input from the overflowing input 4,098 and the valid result at 4,099.
[Measurements](../bench/history/2026_12_14_guarded_calls/README.md)
include both the sequential control and the new case split.
