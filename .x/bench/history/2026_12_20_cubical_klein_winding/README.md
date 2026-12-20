# Compute winding through nested Glue and universe boxes

The [new file](additions.txt) raises cumulative Cubical upstream
f92da774dd687f717fd0db4e095768e1b73c7a8f from
[1,042](../2026_12_20_cubical_substitution_endpoint/checked.txt)
to [1,043 of 1,257](checked.txt) (82.98%). Earlier entries retain
their original evidence. The pinned inventory is unchanged.

The [evaluator change](../../../decisions/2856_klein_winding.md) checks 34 definitions in
[four fresh processes](integration.tsv), using pinned OxCaml,
release and the default 100 million steps per module. Agda 2.8.0
accepted the [same source](sources.sha256) in a separate export
with `--no-default-libraries -i .`.

    ag2o check --jobs 1 --eval-mode MODE --diagnostics compact --include . FILE

The starting build stopped at line 208. An intermediate version
exceeded 12 GB and was terminated while reifying nested systems.
Sharing quoted terms alone and handling either the sides or the
base alone reached the 4 GB trial limit. The combined version
peaks below 316 MB. The focused native suites passed 746 cases,
including both endpoint restrictions. All modes agreed with Agda
on eight reduced examples and eight changed endpoints.

[Alternating reference controls](controls.tsv) checked 86 definitions
in Cubical/HITs/S1/Base.agda. Mean user time fell from 2.4025 seconds
on 5dee69aeb to 2.3675 on B. Peak RSS fell from 308428800 to
306495488 bytes. Other checks ran concurrently.
