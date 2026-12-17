# Refining an earlier higher inductive input

[Samples](runs.tsv) for [decision 2372](../../../decisions/2372_preceding_split.md).
Red19f uses the release checker on 519831347, ix19f adds the split.
The pinned OxCaml compiler built both on the shared arm64 Mac.
Each process ran in Cubical f92da774 with
`ag2o check --jobs 1 --include . --diagnostics compact FILE`.
Successful output matched byte for byte in ABBA order.
Changes in the two-run means follow.

| Root | Wall | User | Peak RSS | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| HITs.Torus.Base | −15.51% | +0.12% | +0.02% | −0.08% |
| HITs.Join.Base | +3.98% | +1.73% | +0.27% | −0.01% |

Concurrent verification affected elapsed times. The two samples per
version and root cannot establish a speed change.
