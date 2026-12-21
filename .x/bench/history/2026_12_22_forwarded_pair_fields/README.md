# Infer a transport witness from a forwarded pair field

The [ABBA controls](controls.tsv) compare `d6d49c82b` (`tt327n`)
and the change on `de61332d6` (`tt328n`). The intervening commits
record package checks. The runs used one job, reference evaluation,
compact diagnostics, default limits and `OCAMLRUNPARAM=o=35`.

All four short controls kept the same output. The reflexivity
control used 0.07% more retired instructions. The explicit transport,
conflicting first field and undetermined witness used fewer. Peak RSS
fell by 32,768 to 81,920 bytes. For `Locales.PerfectMaps` the count
stayed at 399 definitions. Mean user time went from 1.44 to 1.425 s
and peak RSS from 127,139,840 to 125,779,968 bytes.

## Inference

A small reproduction transports a pair along the image of a missing
loop under the identity function. Its type compares the transported
pair to the original. The baseline leaves the loop open. The
candidate checks 11 definitions in each evaluator. Explicit reflexivity
also passes. A conflicting first or second field and an unused
missing witness are all rejected. Agda 2.8.0 with `--double-check`
agrees on acceptance. The conflicting first field still gives a
missing argument here and unequal terms upstream.

Release lint, 2,502 named cases and 30 module system HIR comparisons
passed. Agda and the four evaluators also checked the local field
specification. The full UniMath input remains uncounted. An external
RSS monitor stopped the candidate after 113.74 s user time with
`OCAMLRUNPARAM=o=16`. A second run with `o=10` sampled quotation
of a solved application during termination checking before stopping
at the memory guard.
