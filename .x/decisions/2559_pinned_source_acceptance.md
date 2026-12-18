# Keep rejected sources visible in package coverage

The [inventory](../bench/history/2026_12_19_locale_isomorphisms/README.md#pinned-inventory)
counts successful checks of original paths under their pinned package
settings. Matching an upstream rejection is useful compatibility evidence.
It leaves that path outside the successful checks and inside the denominator.

Three independent checks at 03ade9483 reproduced failures in Agda 2.8.0
and the release checker. Use a fresh export at each revision in
[projects.tsv](../bench/history/2026_12_19_locale_isomorphisms/projects.tsv).
Run `agda --no-default-libraries -i ROOT FILE` and
`ag2o check --jobs 1 --diagnostics compact --include ROOT FILE` from
the package directory. Add `--rewriting` to both commands for cart-cube.

| Package | Root | File | Result |
| --- | --- | --- | --- |
| kitcat | `src` | `src/Core/HLevel/Base.lagda.md` | Termination fails for the cycle between `Σ-is-hlevel` and `inner` at lines 151 and 163. |
| cart_cube | `agda` | `agda/Kan.agda` | No candidate for `Cofib (α ∨ α')` at line 149. |
| one_lab | `src` | `src/Prim/Type.lagda.md` | The library requests `--quote-metas`, which Agda 2.8.0 does not recognize. |

The separate [Mikan results](../bench/history/2026_12_16_markdown_tildes/README.md)
explain 1Lab's choice of options. Keep the [Cubical endpoint check](0705_square_endpoint_oracle.md)
and the original package pins. A different compiler or source revision
would need its own measurements. Whether to add such comparisons remains
open.
