# Preserve predicates in inferred local function types

The [ABBA controls](controls.tsv) compare release `2081b2219`
(`tt340n`) with this change at `dadc5e511` (`tt342n`).
They used one job, reference evaluation, default limits, compact
diagnostics and `OCAMLRUNPARAM=o=25`.

In a nested where module, bind `apply = use n` with
`use : (n : Nat) → P n → Nat`, where `P n` asserts equality of
two copies of a binary tree grown to depth twelve. The local
function and incorrect result controls each retired 54.7% fewer
instructions and used 7,979,008 fewer bytes of peak RSS.
The unresolved input still failed. The two incomplete bundle
controls used 32,768 and 16,384 more bytes of peak RSS. Agda
2.8.0 with double checking agreed with the new positive bundle
case and rejected both controls.

All paired outputs matched. For `CompactBasis` (500 definitions),
mean user time rose from 2.925 to 2.935 s and peak RSS grew by
49,152 bytes. Mean retired instructions fell 0.04%.

## Step functions

The external monitor stopped `tt340n` while quoting the inferred
type of a local continuity proof in `StepFunctions`. Peak RSS
had reached 2,544,795,648 bytes. The run included one stack sample.
The four candidate runs completed 1,214 definitions each at
245,563,392 to 246,595,584 bytes peak RSS. Agda 2.8.0 accepted
the pinned input. The dependent `Dinfinity` still reached the
step limit.

Lint, 2,506 native cases and 30 module system HIR comparisons passed.
