# Metavariable and stuck-family modules

Compared `97e45c961` with the metavariable and inference extraction on
arm64 macOS using the pinned OxCaml compiler and the same native flags.
A temporary executable reused the actual registered case closures from
the inference, narrowing, metavariable, retry, projection pruning,
spine and trial suites. It ran one execution per case with a full
collection before each allocation reading. Samples ran in ABBA order.

The reference and candidate returned identical result and progress output
for all 252 cases in the full native test executable. Of the 72 measured
cases, 71 allocated the same number of bytes in every sample. The case
`should check a projected call's companion equation before assignment`
allocated 60,696 bytes in both reference samples and 59,992 bytes in both
candidate samples. The comparison includes the construction of each
case's inputs and its assertions. The short per-case CPU readings show
run-to-run variation.

A first extraction added one captured word in local recursive membership
checks. Exact allocation sampling with Memprof located it in the
`rigid_outside` and `eta_unit_type` closures. Explicit calls to the helper
preserved their original allocation. The companion equation search also
passes its comparison callback directly through its existing traversal.

[Raw samples](samples.csv) · [Decision](../../../decisions/1686_unification_inference.md)
