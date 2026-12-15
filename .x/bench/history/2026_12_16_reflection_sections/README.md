# Reflection across module sections

## Package coverage

Use [agda-unimath at 6ccc9c784201](https://github.com/UniMath/agda-unimath/tree/6ccc9c784201eb7c07f0cdc4eb646d20c5d36817)
from the [manifest](../../../fixtures/manifest.json). All three roots were
absent from the [previous cumulative list](../2026_12_15_measurable_ledger/current.txt).
The solver and the aggregate became checkable with the
[reflection changes](../../../decisions/2107_reflection_sections.md).
The foundation module already passed in reference mode at `159f9049`.

Agda 2.8.0 accepted each root with `agda --no-default-libraries src/ROOT`
from a separate copy of the package with normal interface reuse. A recursive
comparison of the two source trees, excluding `*.agdai`, found no differences.
The Ag2O command for each fresh process was
`ag2o check --jobs 1 --diagnostics compact --eval-mode MODE --include SRC SRC/ROOT`,
where `SRC` is the pinned package's `src` directory. The checker used its
default limits. An external memory guard did not fire. Output was identical
across all four evaluators for each root.

| Root under `src/` | Definitions | Reference s | Cached s | Native s | Projection s | Peak RSS bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `foundation/coherently-invertible-maps.lagda.md` | 4 | 1.53 | 1.39 | 1.33 | 1.34 | 143,245,312 |
| `reflection/precategory-solver.lagda.md` | 20 | 7.73 | 7.30 | 7.11 | 9.57 | 742,604,800 |
| `reflection.lagda.md` | 0 | 26.19 | 26.41 | 25.86 | 28.09 | 2,145,533,952 |

The aggregate imports its members and declares no definitions of its own.
These timings are acceptance measurements after all four changes. On
`159f9049` the solver stopped at line 265 while inspecting an opaque term.
After the section and reduction fixes, it reached the applied projection
at line 278. Neither failure supplied an equivalent timing baseline.

## Equal-output measurements

Build the CLI with OxCaml 5.4.0+ox on macOS arm64, Apple M2 Max.
Starting from `159f9049`, apply only the four changes below in order.
Each row compares a build immediately before the given change (A) and
one immediately after it (B). The commits identify the corresponding
patches on main. Run each CLI invocation in a new process under
`/usr/bin/time -lp`, using the command above in reference mode and
the same include path. Compare standard output byte for byte. Every
process returned zero and produced the expected definition count.

| Change | Workload | Definitions | Wall seconds A B B A | Retired instructions A B B A | Peak RSS bytes A B B A |
| --- | --- | ---: | --- | --- | --- |
| `1951aa9a` | Sections | 62 | 0.29 0.28 0.28 0.30 | 2596483896 2587242785 2585186302 2585933283 | 56311808 56360960 56459264 56557568 |
| `63f04a54` | Reduction | 155 | 0.01 0.01 0.01 0.01 | 125309441 125596950 125559128 125125761 | 20692992 20594688 20594688 20692992 |
| `f7dc8625` | Normal forms | 107 | 0.04 0.02 0.02 0.02 | 158623087 156270036 156542163 155338187 | 21643264 21610496 21676032 21626880 |
| `2406f18d` | Written terms | 105 | 0.03 0.03 0.02 0.03 | 152096217 151924270 150924005 152420422 | 21315584 21282816 21250048 21282816 |

Retired instructions changed by −0.19%, +0.29%, −0.37% and −0.55%
respectively, comparing the two means in each row. Exposing the reduced
head costs extra work even when the macro discards it. These short runs
on a shared machine do not establish a speedup.

- Sections used `reflection/type-checking-monad.lagda.md` unchanged.
- Reduction used the `Tag` example from `reflection_declarations_test.ml`.
  Keep the inspector declaration, discard the result of `reduce` in the
  macro and unify the hole with `quoteTerm (mk zero)`. Check 150 distinct
  declarations of type `Alias zero` using this macro.
- Normal forms used the `Tag` inspector in `quotation_context_test.ml`.
  Set the receiver type to `Box (Nat → Nat → Nat)`, expect both trailing
  arguments to be visible, and check 100 distinct proofs with
  `Tag (Box.pick b x x)` as the result.
- Written terms used the `quoteTerm` equality in the same file with
  this explicit receiver type, 100 distinct proofs and the same two
  visible arguments.

The native quotation suite passed 23 cases. The metaprogram suite
passed 66 cases and its reflection differential check.
