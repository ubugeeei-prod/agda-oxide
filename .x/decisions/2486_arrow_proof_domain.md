# Inspecting the proof domain of a returned arrow

A function such as less-antirefl can return a negation. Its final
proof argument is behind an alias. Reuse the pattern field check for
a fully applied wrapper whose body is an explicit arrow on the last
parameter. Require the datatype named in that parameter to match the
inferred goal. Keep the argument spine opaque.

Agda 2.8.0 with double checking and the native checker accept the equal
indices and reject the successor. All 111 macro cases and the reflection
differential pass. Numeric.Nat.Prime passes line 190 and stops on the
next branch at line 191.

See the [control measurements](../bench/history/2026_12_18_arrow_proof_domain/README.md).
