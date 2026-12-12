# Keep the default native linker

[Linux x64 measurements](../bench/history/2026_12_12_linux_linkers/README.md)
show shorter relinks with both alternatives, but at most an 11 ms median
difference in a fresh Dune build lasting about 7.5 seconds. Wild also
reported an unsupported GCC plugin. Keep the compiler's default linker.
Revisit the choice if linking many native tests dominates verification.
Measure end-to-end time and memory under concurrent links before making
any CI change.

Retire the one-off workflow and driver after collecting the measurements.
The normal verification inventory includes OxCaml files in benchmark
history, so keeping this program there would require a permanent tested
and specified component. The exact experiment remains available in the
linked revision. Keep the existing verification rules.
