# Section domains in sum eliminations

Compare `b75c3d41` with [decision 0966](../../../decisions/0966_section_operand_domains.md).
On the eight standard library v2.4 sources containing ` ∘_`,
`agx check --jobs 1 --include SRC SRC/file` went from seven successes
to eight. The seven earlier successes produced identical output.
[Per-file outcomes](roots.tsv) use paths relative to the source directory.
Union previously failed at 80:13, so it is excluded from the timings.

Darwin arm64, OxCaml 5.4.0+ox, Dune development builds.
Use `/usr/bin/time -lp` on a fresh process for each invocation.
Discard a warm pair, then alternate order over nine pairs, starting
with the changed binary. Both versions checked the same definition
counts in every sample. The table gives medians, baseline then changed.

| Input | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | --- | --- | --- | --- |
| [Sections](sections.csv) | 0.12 → 0.12 | 0.10 → 0.10 | 22331392 → 22347776 | 1200363174 → 1174599370 |
| [Relation.Binary.Construct.Intersection](intersection.csv) | 0.08 → 0.07 | 0.07 → 0.07 | 31817728 → 31752192 | 655605147 → 656510113 |
| [Data.Nat.Properties](properties.csv) | 0.35 → 0.35 | 0.32 → 0.32 | 93618176 → 93716480 | 2934554743 → 2936513884 |

The standard library controls checked 164 and 2,099 definitions once
per invocation. Retired instructions rose by 0.14% and 0.07% there,
and fell by 2.15% on sections. User time was unchanged at this precision.

To reproduce the sections workload, start a `--safe --without-K` module
`section_bench` importing `Agda.Builtin.Nat using () renaming (Nat to ℕ)`
and `Agda.Builtin.Bool` openly. Copy the sum, eliminator and composition
from the [hidden section input test](../../../../agda-oxide/semantics/elab/expressions/heads_test.ml)
up to the anonymous module. Add 128 definitions named `lift0` through
`lift127`, each of type `(ℕ → Bool) ⊎ (ℕ → ℕ) → ℕ → Bool ⊎ ℕ`.
Use `[ left ∘_ , right ∘_ ]` at even indices and
`[_,_] (left ∘_) (right ∘_)` at odd indices. Agda 2.8.0 double-checked
this input. Pass the path 16 times to `agx check --jobs 1`
(133 definitions per root).
