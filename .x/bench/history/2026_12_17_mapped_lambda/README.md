# Goal inference for a mapped lambda

[Measurements](runs.tsv) for [decision 2371](../../../decisions/2371_mapped_lambda.md).
Red19c uses the release checker on 5c72b3a39, det19c adds the guard.
The pinned OxCaml compiler built both. Each process ran on the shared
arm64 Mac in Cubical f92da774 with `ag2o check --jobs 1 --include .
--diagnostics compact FILE`. Both roots produced identical output in
ABBA order. Changes in two-run means follow.

| Root | Wall | User | Peak RSS | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| HITs.Torus.Base | −15.98% | −2.97% | +0.63% | −0.29% |
| Algebra.OrderedCommRing.Properties | +17.84% | −1.30% | +0.14% | −0.06% |

Concurrent builds and checks ran throughout. The ordered ring wall
time increased despite fewer instructions. Its baseline wall times
alone ranged from 49.22 to 63.87 seconds. Neither root establishes a
stable speed change.
