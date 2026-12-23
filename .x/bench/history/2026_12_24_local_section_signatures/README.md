# Keep completed calls in fully applied local sections

Release A (c61b97224) and B (the [change](../../../decisions/3824_local_section_signatures.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5750 and 1.6375 seconds
of user CPU. Maximum resident sizes were 205242368 and 205225984
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.8850
and 2.8675 seconds with peak resident sizes of 276004864 and 276627456 bytes.

A second series used the same order and workloads. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.3925 and 1.4000 seconds
with peak resident sizes of 205733888 and 204963840 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.0750 and 1.9875 seconds
with peak resident sizes of 274890752 and 276463616 bytes.

User CPU changed by 4.0% and 0.5% for Substitution, and by
-0.6% and -4.2% for Function-universe. These controls include
other activity on the host and establish no general speedup.

## Local section

Use the local clause in the [applied module test](../../../../agda-oxide/semantics/elab/declarations/applied_modules_test.ml)
with depth 18 and `(suc m)` for both the argument and result index.
Save it as `Demo.agda`. Agda 2.8.0 with `--no-libraries --double-check`
accepted this input. The [eight fresh runs](local_section.tsv) used
`ag2o check --jobs 1 --eval-mode reference --diagnostics compact Demo.agda`
with the default limits. All returned the same 11 definitions. Mean user
CPU changed from 0.4900 to 0.0025 seconds, peak RSS from 73482240 to
19251200 bytes and mean retired instructions from 5932240877 to
208353560. Timings include process startup and host contention.

## PointwiseTensor proof

Run the [category command](../../../decisions/3808_categories_import_pairs.md)
on `Functor.Monoidal.PointwiseTensor` with fresh release processes in the
order below. Column two gives the position of the resource diagnostic.

| Build | Position | Wall s | User s | System s | Peak RSS bytes | Instructions |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| A | 631:82 | 174.92 | 171.11 | 1.42 | 3232202752 | 1792890819448 |
| B | 662:11 | 239.18 | 178.81 | 1.90 | 2894512128 | 1716654214412 |

A stopped opening the left unitor. B reached the braiding proof.
Both terminated with status 3. B took 7.70 more user seconds and
peaked 337,690,624 bytes lower while processing more of the file.
The control and target runs shared the host with other checks.
