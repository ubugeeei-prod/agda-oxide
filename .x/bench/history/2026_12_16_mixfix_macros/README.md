# Mixfix macros in checking and inference

[Resolving the complete operator](../../../decisions/2207_mixfix_macros.md)
allows `Tactic/Rewrite/Tests.agda` in `standard_library_meta` to quote
the proof passed to `_≈:_`. The baseline treated it as an ordinary
argument of type `Term` at 19:5. The candidate reaches the macro at 19:8
and still refuses inspection of a withheld reflection. Agda 2.8.0
accepts that source. It stays outside the passing set.

## Verification

Agda 2.8.0 with `--no-libraries --double-check` and all four Ag2O
evaluation modes accepted `metaprograms.agda`, including the new
equality between the prefix and infix forms. Two reduced sources check
inferred and checked applications, qualification, a local operator
shadowing a macro and an operand quoted as a name. Four negative
controls reject a result with the wrong type, an ordinary operand with
the wrong type, a compound expression as a name and a false equality.
All verdicts agreed. The metaprograms, quotation, operators and
elaboration native tests passed 260 cases, and lint passed.

## Equal output

[ABBA samples](samples.tsv) compare the implementation at `09e72c7a`
with `df6e5a87` using the [pinned module and include roots](../2026_12_16_inferred_telescopes/README.md).
Both binaries checked `Tactic/Eta.agda` in reference mode with identical
compact output for 13 definitions. This exercises ordinary operators
and prefix macros. `Tactic/Rewrite.agda` also checked 105 definitions.

Darwin `/usr/bin/time -lp` measured fresh processes on a shared Apple
M2 Max with OxCaml 5.4.0+ox. Median wall time moved from 5.39 to 5.31 s,
user time from 5.280 to 5.205 s, peak RSS from 337,076,224 to
334,307,328 bytes and retired instructions from 46.537 to 46.248
billion. The wall-time ranges overlap.
