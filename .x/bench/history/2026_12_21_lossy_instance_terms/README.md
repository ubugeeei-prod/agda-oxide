# Restrict the ordinary instance scan to unique inference

The [correction](../../../decisions/2918_lossy_instance_terms.md) restores the 28 definitions of
`synthetic-homotopy-theory/descent-data-equivalence-types-over-pushouts.lagda.md`
in Agda Unimath under the default budget in
[all four modes](integration.tsv). This restores a cumulative entry.
The integrated build at f48bfe82b exhausted its budget in reference mode.

The [ABBA control](controls.tsv) compares the last successful build
before the regression (9063995c6) with the corrected build on f48bfe82b.
Each release run checked those same 28 definitions with one job in
reference mode. Mean user time changed from 8.025 to 7.695 seconds.
Maximum RSS rose from 536,772,608 to 551,288,832 bytes.

A reference replay of `Definition/Conversion/EqRelInstance.agda` in
logrel-MLTT still checked 137 definitions in 49.60 s user time with
3,912,957,952 bytes maximum RSS and 419,122,761,428 retired
instructions. Compare the [earlier measurements](../2026_12_21_completed_let_calls/README.md).
