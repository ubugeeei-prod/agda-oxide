# Separate face restrictions and transport line inspection

Place face environments, branch restriction, Glue field readback, and
transport line comparison in Unify_faces. These helpers operate on Term
and Eval. Conversion keeps its recursive judgments and forwards the
existing public Unify paths to the same operations.

The 589-line module moves the existing resource bounds, borrowed
comparison callback, and order of substitutions together. Unify now
occupies 6,746 lines. Focused native runs produced identical named output
for all 252 cases. Agda 2.8.0 checked the colocated face specification
with the safe and without-K flags. Repeated success and bounded-fallback
workloads consume the same fuel and allocate the same number of bytes.

[Measurements](../bench/history/2026_12_15_unify_faces/README.md)
