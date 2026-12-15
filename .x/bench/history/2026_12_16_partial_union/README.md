# Cubical Mini partial union

[Decision 2134](../../../decisions/2134_partial_union.md) covers the
family and agreement checks. Cubical Mini is pinned to
`fba95bc9622375fa5920851f13e7492f1adaf36e`. On macOS with OxCaml
5.4.0+ox the executable at 65783eed has SHA-256 prefix `8f4d7c14b205`
and the candidate at b1d17153 after 27e38942 has prefix `63bb47cfc8a6`.

## Original module

Use the package root with its original `.agda-lib` flags. Run
`check --jobs 1 --diagnostics compact --eval-mode "$mode" --include src src/Foundations/Prim/Extension.agda`.
The base fails at 20:27 with an unsolved implicit argument. Reference,
cached, native and projection modes on the candidate check one
definition with default limits.

Pinned Agda 2.8.0 accepts the same file with
`--no-default-libraries --ignore-interfaces`. Adding `--double-check`
reports `RelevanceMismatch` at 20:27 while checking `A p` as the
solution of the family metavariable. The two colocated specifications
pass with `--no-libraries --double-check` and in all four Ag2O modes
with 17 and 10 definitions.

All four modes agree with ordinary Agda on 17 variants.

- Seven pass. Write the level, family or both, use holes for those two
  parameters, restrict the same partial element to both faces, or
  reduce at either endpoint with equal sides.
- Ten fail. Change the subtype boundary on one side, use a wrong
  face, swap a proof domain, leave a side open, give either endpoint
  conflicting sides, supply too few arguments, join distinct partial
  elements, or use a foreign result family with the argument inferred
  or explicit.

Owned cubical examples 45 and 46 retain their acceptance and rejection
respectively. Native tests pass 129 elaboration, three head elimination,
114 expression and 21 datatype positivity cases plus the interval
differential. `dune build @lint` passes.

## Equal-output comparison

Copy the original module to `src/cmexplicit.agda` and rename its
module to `cmexplicit`. Replace only its last line with

```agda
partial-pushout i j {A} u v = primPOr i j {A = A} (λ z → outS (u z)) (λ z → outS (v z))
```

Use the same checker flags in reference mode. Both builds print
byte-identical output. Across three ABBA blocks of
[`/usr/bin/time -lp` samples](samples.tsv), median wall time was
0.01 s for both. Median maximum RSS increased from 12,173,312 to
12,288,000 bytes and median retired instructions changed from
53,652,190 to 53,463,463. This small control exposes the cost of the
agreement check. It is too short for a throughput claim.
