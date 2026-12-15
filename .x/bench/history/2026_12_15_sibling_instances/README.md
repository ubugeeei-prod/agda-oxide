# Visibility of generated instance signatures

On ff37c6790, compare the original checker (before) with the early
candidate binding (trial). Both use the pinned OxCaml 5.4.0+ox development
profile on arm64 macOS. Run the generated declaration workload from the
[registration benchmark](../2026_12_15_reflected_instances/README.md)
as module Many, using instance′ instead of visible for all 180 declarations.
Agda 2.8.0 double-checked that source. With `check --jobs 1 --diagnostics
compact Many.agda`, stdout agreed on all 181 definitions across eight
alternating process pairs measured by `/usr/bin/time -lp`.

The [samples](samples.csv) include slow starts on a shared machine.
Median wall times were 30 and 45 ms. Median user CPU was 20 ms both
ways. Mean retired instructions increased 0.13% and mean maximum RSS
fell 0.08%. This workload measures a registry with many entries, without
using those ambiguous candidates to discharge any goal.
