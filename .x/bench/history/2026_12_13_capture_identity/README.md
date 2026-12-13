# Reflexivity of a path between groups

In Cubical f92da774, copy lines 1–54 and 140–149 of
`Cubical/Algebra/Group/GroupPath.agda` to a fresh module. Keep the
library options and `--lossy-unification`. Append the following probe.

```agda
self : {F G : Group ℓ} (f : GroupEquiv F G) → uaGroup f ≡ uaGroup f
self f = refl
```

Agda 2.8.0 accepts it. The previous Ag2O exhausts its default step
budget. [Comparing captures after assignment](../../../decisions/1131_capture_identity.md)
checks all 61 definitions in reference, projection, native and cached
modes. A reference run took 4.60 user seconds and 283,475,968 bytes
of peak RSS. The original module and the isolated composition proof
still exhaust the budget. Neither probe counts toward coverage.

## Control with path variables

Replace the probe with this control, accepted by both builds and Agda.

```agda
uaCompGroupEquiv : {F G H : Group ℓ} (p : F ≡ G) (q : G ≡ H)
                 → cong ⟨_⟩ (p) ∙ cong ⟨_⟩ (q) ≡ cong ⟨_⟩ (p ∙ q)
uaCompGroupEquiv p q = sym (cong-∙ ⟨_⟩ (p) (q))
```

Run `/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact --include ROOT FILE`
on Apple Silicon with the pinned compiler. Alternate binary order for
[eight pairs](pairs.csv). All outputs agree on 61 definitions.
Other checks ran concurrently. Median retired instructions increased
by 0.18% and peak RSS by 1.5 MB.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| 59a0d8ab | 2.255 | 2.20 | 231,948,288 | 22,396,123,984 |
| Raw capture comparison | 2.265 | 2.20 | 233,431,040 | 22,436,629,676 |
