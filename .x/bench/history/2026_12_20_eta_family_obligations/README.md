# Recover the family type of an eta-expanded dependency

Release A (b2349f4c7) and B (the [change](../../../decisions/2813_eta_family_obligations.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8250 and 0.8325 seconds
of user CPU. Maximum resident sizes were 201834496 and 201785344
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.2800
and 2.0300 seconds with peak resident sizes of 291028992 and 291962880 bytes.
