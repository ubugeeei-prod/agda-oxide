# Infer implicit universes across record fields

Each run checked Locales.Compactness.Definition and Locales.Frame together
with the TypeTopology source include, one job, compact diagnostics and
reference evaluation in release mode. Output was identical on 6363b334b
(refinedBind) and the new checker (fieldScope).

The [first group](controls.tsv) took 2.13 and 2.11 s before, 2.09 s
twice after. In the [repeat](repeat.tsv) times were 2.13 s twice before
and 2.11 s twice after. Maximum RSS across both groups changed from
165,806,080 to 164,757,504 bytes. One repeat used slightly more
instructions than the baseline.
