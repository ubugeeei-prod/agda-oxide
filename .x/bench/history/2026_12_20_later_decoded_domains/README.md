# Wait for a decoded domain after a variable pattern

Release A (316ad2704) and B (the [change](../../../decisions/2838_later_decoded_domains.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.0275 and 1.0125 seconds
of user CPU. Maximum resident sizes were 202113024 and 202555392
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.3025
and 2.0450 seconds with peak resident sizes of 293748736 and 292438016 bytes.
