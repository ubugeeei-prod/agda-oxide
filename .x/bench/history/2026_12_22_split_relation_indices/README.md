# Retain completed calls in both indices of a split relation

Release A (9c4260d1e) and B (the [change](../../../decisions/3595_split_relation_indices.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5975 and 1.6625 seconds
of user CPU. Maximum resident sizes were 205094912 and 205209600
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.0400
and 3.0175 seconds with peak resident sizes of 275824640 and 276267008 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.7450 and 1.7650 seconds
with peak resident sizes of 205029376 and 205045760 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 3.0100 and 2.9950 seconds
with peak resident sizes of 276627456 and 275906560 bytes.

Substitution used 4.07% more user CPU in the first series and 1.15%
more in the repeat. Function-universe used 0.74% and 0.50% less.
Mean instruction counts moved by less than 0.1% on each control.
Other builds ran on the host. The first series began after the
incremental test run had finished.

Run the [depth-twelve relation test](../../../../agda-oxide/semantics/elab/clauses/clauses_proof_elimination_test.ml)
as Demo.agda with the same process options, built-in imports and
500,000 steps. Both releases checked eleven definitions with identical
output across [eight runs](relation.tsv). Peak RSS decreased from
49,528,832 to 17,874,944 bytes. Mean retired instructions decreased
by about 86%. The shorter CPU readings round to zero.
