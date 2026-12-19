# Keep private signatures inside their instance block

Release A (c41285cb3) and B (the [change](../../../decisions/2655_private_instance_members.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.9350 and 0.8650 seconds
of user CPU. Maximum resident sizes were 200785920 and 200851456
bytes respectively. Other checks ran concurrently.

The same [alternating order](fibration.tsv) checked Cubical Mini's
`src/Functions/Fibration.agda` with its manifest root and the same
options. All eight outputs matched. Mean user CPU times were 1.1575
and 1.0525 seconds with peak resident sizes of 135561216 and 135479296 bytes.
