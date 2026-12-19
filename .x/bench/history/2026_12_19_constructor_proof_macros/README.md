# Constructor proof macros in Agda Prelude

All [132 earlier successes](replay.tsv) agree in reference, cached,
native and projection modes with [decision 2691](../../../decisions/2691_constructor_proof_macros.md)
applied to `36bb9f33e`. Release checks used the manifest include
root, compact diagnostics, one worker, default budgets and up to 32
targets per invocation. The two warnings in System.FilePath concerned
abstract imports. No new paths are counted.

[Two ABBA rounds](controls.tsv) checked Numeric.Nat.Prime.Properties
in fresh reference processes. A used the production sources of
`3fa3bc503`. B added the delay for the second constructor field.
All eight runs checked 22 definitions. Mean user CPU moved from
3.310 to 3.270 seconds and peak RSS from 100,155,392 to 99,909,632
bytes. Concurrent jobs affected timing.

The metaprogram, instance, elaboration and termination suites passed.
Agda 2.8.0 also accepted the seven outstanding source files with
`--double-check --no-libraries` and the source root on a separate
export, with a rewrite warning in Tactic.Nat.Auto.Lemmas.
