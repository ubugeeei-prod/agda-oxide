# Infer a copied pair tail under a later proof split

Graded Type Theory previously stopped at the implicit witness in
Definition.Conversion.Decidable line 405. The release build with
this change on `fce714d96` checks 2,722 definitions in reference
mode with one job, compact diagnostics, default checker limits and
`OCAMLRUNPARAM=o=20` for runtime garbage collection. It used 106.23 s
user and 3,842,670,592 bytes peak RSS. Agda 2.8.0 checked this file
with the package manifests in 111.16 s elapsed.

The [14 small examples](examples.tsv) agree with Agda double checking
after this change. Five more pass. All six negative examples still fail.
An extra unrelated binder can still leave the witness unresolved.
Lint and 297 named cases passed. The native cases cover incorrect
slot order, a repeated field, a distinct constructor and a wrong index.

The [reference controls](controls.tsv) use ABBA order with a for
the baseline and b for the candidate. Repeat the two nested matches
200 times with explicit witnesses. Both builds check 808 definitions.
Mean user time rose from 0.060 to 0.065 s and peak RSS changed from
32,604,160 to 32,587,776 bytes. With a wrong index appended at the
end, the diagnostic is unchanged. Mean user time rose from 0.065 to
0.070 s and peak RSS changed from 32,702,464 to 32,653,312 bytes.
Mean retired instructions changed by less than 0.1% on either test.
