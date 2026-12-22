# Reuse completed reads of reopened signature lambdas

Release A (81d837f83) and B (the [change](../../../decisions/3653_shared_signature_reads.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.3975 and 1.3000 seconds
of user CPU. Maximum resident sizes were 204980224 and 205471744
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.9400
and 2.8950 seconds with peak resident sizes of 287047680 and 286195712 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.4225 and 1.4275 seconds
with peak resident sizes of 205094912 and 205471744 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.9100 and 2.8775 seconds
with peak resident sizes of 286638080 and 286457856 bytes.

User CPU changed by -7.0% and 0.4% for Substitution, and by
-1.5% and -1.1% for Function-universe. These controls include
other activity on the host and establish no general speedup.

## Copied signatures

Compare the release versions on Equality's
`src/Modality/Commutes-with-Erased.agda` in reference mode with
one job, the manifest includes, default limits, compact diagnostics
and `OCAMLRUNPARAM=o=25`. Both processes reported 1,980 definitions.
Measurements from `/usr/bin/time -lp` on a shared machine follow.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| 81d837f83 | 110.54 | 74.76 | 3745284096 | 716731962511 |
| Changed | 117.99 | 60.10 | 1743273984 | 572175160285 |

Peak RSS fell 53.5% and elapsed time rose 6.7% in this pair.
