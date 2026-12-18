# Preserve family calls through applied module signatures

In TypeTopology, `UF.Logic` reexports `Truncation pt` inside
`AllCombinators`. The consumers use lossy unification. Reducing
`P holds` to a first projection during either opening loses the
argument that identifies the entire pair. The proof field then stays
open at PerfectMaps line 191 and Point.Properties line 118.

For an ordinary member of a parameterized module with a leading
implicit binder after application, reuse the existing checked variable
substitution when available. This preserves the family even when the
exporting file uses ordinary inference. For the readback fallback use
the signature quoter. It retains scoped calls in lossy mode and uses
ordinary quotation when a discarded argument would escape. Keep the
existing projection, rewriting and operand capture guards.

The two-file test in `applied_arguments_test.ml` opens a section at a
variable, then opens its exports at Nat. Each intervention alone left
the implicit pair unresolved. With both, Agda 2.8.0 with double checking
and all four evaluator modes agree. Lossy inference and an explicit
pair pass. Ordinary inference leaves a goal, and an incompatible
explicit pair fails conversion. No rule infers the second field from
the first projection alone.

The [measurements](../bench/history/2026_12_19_applied_families/README.md)
include two unchanged successful checks. Whether other binder shapes
need similar treatment remains open.
