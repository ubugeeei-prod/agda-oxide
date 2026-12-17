# Applying a point clause at a path endpoint

Compare cbd85a90a (red21c) against the [endpoint
change](../../../decisions/2385_point_endpoints.md) on that revision
(point21f) with pinned OxCaml, release profile, on an M5 Pro.
From Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f use
`/usr/bin/time -lp ag2o check --jobs 1 --include . --diagnostics compact
Cubical/PATH.agda`, in a fresh process each time. Both controls have
identical successful output in all [ABBA runs](runs.tsv).

| Root | Elapsed | User CPU | Max RSS | Instructions |
| --- | ---: | ---: | ---: | ---: |
| HITs.Torus.Base | −20.81% | −5.46% | +0.30% | +0.49% |
| Data.Nat.Properties | −14.50% | −4.44% | 0.00% | −0.48% |

Each entry compares means of two samples. Torus uses slightly more
memory and instructions. Elapsed times varied under concurrent builds.

For the [first clause example](../../../../agda-oxide/semantics/elab/clauses/point_endpoints_test.ml)
use `--safe --cubical` and define Nat locally with zero and suc to
remove the larger builtin import. In reference, cached, native and
projection the program checks nine definitions at 249 steps. At 248
steps each fails in Agda.Primitive.Cubical. With builtin naturals the
minimum for the entire program is 540, set by Agda.Builtin.Nat.
These two thresholds cover imports and do not isolate the endpoint cost.
The baseline reports an endpoint mismatch under the default limit.
