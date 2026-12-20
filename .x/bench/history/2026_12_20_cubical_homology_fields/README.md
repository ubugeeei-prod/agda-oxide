# Reuse completed function field comparisons during settlement

The [change](../../../decisions/2884_field_retries.md) moves the first resource failure in upstream
Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f
`Cubical/Algebra/ChainComplex/Homology.agda` from
`finChainComplexMap→HomologyMapComp` to
`finChainComplexMap→HomologyMapId`. The full file still exceeds the
default budget. The coverage ledger is unchanged.

For the [prefix checks](integration.tsv), take the first 122 lines
through the composition law and rename the final module component to
`HomologyPrefix`. Agda 2.8.0 accepted it in a separate export. The
1b6872aa1 release build exhausted the default budget in reference mode
after 26.29 user seconds with 1,648,918,528 bytes maximum RSS. All
four modes now check 36 definitions. Each process used one job,
compact diagnostics, `--include .` and the default step and depth limits.

[Two ABBA sequences](controls.tsv) compared that baseline (A) with
this change (B) on KleinBottle.Properties, reference mode with the
same settings. All checked 34 definitions. Mean user CPU was 3.360
and 3.218 seconds. Peak RSS increased from 327,008,256 to 332,038,144
bytes. Other checks ran concurrently. The native suites passed 1,390
named cases and `@lint`.
