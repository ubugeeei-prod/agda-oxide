# Seal adjacent nonterminating signatures

In each ABBA comparison the four Club modules Term, Term.Eval, Term.Show
and Type produced identical output with the manifest includes in reference
mode, one job and compact diagnostics. Compare the release binary from
570dd9323 (etaArg) with the changed checker (sealGroup).

In the [first group](controls.tsv) wall time moved from 0.55 and 0.54 s
to 1.27 and 0.57 s. The first changed run was slower. In the
[repeat](repeat.tsv), times moved from 0.55 and 0.54 s to 0.53 and 0.55 s.
Peak RSS rose from 63,275,008 to 64,094,208 bytes over both groups.
These controls cover the existing shared signature in Text.Parse.
