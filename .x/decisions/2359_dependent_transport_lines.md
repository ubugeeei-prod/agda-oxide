# 2359. Close a result family before applying its filler

Reading the family for a second projection or a function result forced
a shared proof before the transport had selected a point. In Cubical
SuspensionMap this happened inside the homomorphism proof at line 568.
The release checker exceeded the memory guard even on a prefix.

Reuse the bounded [field abstraction](../../agda-oxide/semantics/core/eval/eval_function.ml)
for these two dependent lines under lossy inference. Keep independent
values in the closure, abstract occurrences of the fresh coordinate and
fall back to ordinary readback on unsupported shapes. Operand capture
and rewriting retain their previous behavior. The ordinary field entry
point and its demand policy stay unchanged.

For a function, abstract the interval outside the binder for the
argument. Place this family after the filler in the environment so that
the first extra slot still denotes the filler. Apply the family to the
current interval point and then to the filler at that point. For a
dependent pair, keep the existing filler construction and close the
four components separately.

The [FieldLine model](../../agda-oxide/semantics/core/eval/eval_function.agda)
shows pointwise agreement after applying equal fillers given the
closure relation. This assumes the live-slot bound. The native test
compares the ordinary and retained lines at zero, one and a neutral
point in all four modes, and checks the cost of constructing each line.

The [measurements](../bench/history/2026_12_17_dependent_transport_lines/README.md)
separate the completed prefix from the whole module. Conversion in the
surjectivity proof remains expensive.
