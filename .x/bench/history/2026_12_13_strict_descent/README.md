# Strict descent and glued sections

The [five new sources](added.txt) at Cubical f92da774 passed in
one reference invocation with five jobs, the checkout as include root,
compact diagnostics, default limits and empty stderr. In order, the
definition counts were 20, 48, 0, 12 and 0. Agda 2.8.0 accepted
Checked412 importing the same list in order (SHA-256
`aff0ea29a65fc43a38135f5c5aa2d60525ba1946d8807766ddc9469625917f7d`).
Use the [ordinary importer flags](../2026_12_13_reflected_set/README.md).
The [627 cumulative paths](checked.txt) include the [previous 622](../2026_12_13_record_operators/README.md).

Before [strict descent](../../../decisions/1077_strict_descent.md),
Fin.Arithmetic exhausted even a diagnostic 220 million step limit.
The full file now passes at the default 100 million limit, including
the two private computations modulo 1024 and 8192. Agda with double
checking and agx both checked eval.agda (1,201 agx definitions).

The [glued section rule](../../../decisions/1078_glued_sections.md)
lets Sequence.Properties pass line 82. Across both changes reference,
native, cached and projection agreed with Agda on seven positive and
five negative reduced examples. Core and elaboration tests and the
owned feature suite passed. SequentialColimit.Base still requires
`--lossy-unification`.

## Equal-output control

Use the [alternating procedure](../2026_12_13_level_sums/README.md)
with HITs.FiniteMultiset.Properties and HITs.S2.Base, one job and
reference evaluation. All [eight pairs](pairs.csv) after warmup
had identical success lines (52 and 4 definitions). Other corpus
checks ran concurrently.

| Apple Silicon macOS, medians | Wall (s) | User (s) | Peak RSS (bytes) | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| b5e545e8 | 1.175 | 1.020 | 130,859,008 | 7,614,086,246 |
| Combined changes | 1.220 | 1.050 | 130,957,312 | 7,634,159,231 |

Wall time rose 3.8%, user time 2.9% and instructions 0.26%.
Keep these changes for the newly completed source checks.
