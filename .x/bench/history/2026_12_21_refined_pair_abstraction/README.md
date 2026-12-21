# Carry specialized fields into a with-function

After [carrier refinement](../2026_12_21_nested_carrier_indices/README.md),
the reference checker now accepts all 50 definitions in Agda
Unimath's ethane example. The pinned release took 56.21 s user
and 2,634,432,512 bytes peak RSS with one job and compact diagnostics.

[Probes](probes.tsv) compare Agda 2.8.0 with double checking to the
four evaluator modes. Six positive and twelve negative cases agree.
One positive (`wcdep`) still leaves an implicit projection argument
unsolved at 29:23. Its explicit variant passes. Lint and 1,186 named
tests passed, including reduction of both branches and rejection of
erased access, scope escape and a wrong result type.

[Paired controls](controls.tsv) check 200 definitions including 96
paired with-clauses in ABBA order. The release at `843594821`
(`eth132n`) used 0.01 s user in both runs. The change (`eth133n`)
used 0.01 and 0.02 s. Both peaked at 25,772,032 bytes RSS.
