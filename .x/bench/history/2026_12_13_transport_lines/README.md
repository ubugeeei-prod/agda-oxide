# Stuck transport families in Cubical

Use [unmodified upstream Cubical](https://github.com/agda/cubical/tree/f92da774dd687f717fd0db4e095768e1b73c7a8f)
and pinned OxCaml development builds on Darwin arm64. Run
`agx check --jobs 1 --eval-mode native --diagnostics compact --include ROOT`
with the paths below the same root. Keep the default 100 million steps
and omit the corpus runner's 30-second timeout.

On Cubical/Algebra/AbGroup/Base.agda, 4cf6574e exhausted the step
budget after 33.26 s with peak RSS 1,843,970,048 bytes. The
[family comparison](../../../decisions/1015_transport_lines.md)
checked all 260 definitions in 73.70 s (53.30 user seconds) with
peak RSS 3,140,583,424 bytes. The baseline stopped early, so these
times measure different amounts of work. A second process checked
AbGroup.Instances.DirectProduct (two definitions) then ran out of
steps on AbGroup.Instances.Int. Agda 2.8.0 accepted all three.
Keep these results separate from the timed corpus report and the
[378 default evaluator successes](../2026_12_13_path_with/README.md).

## Equal-output control

Check Algebra.Group.Base, Algebra.Monoid.Base and Foundations.Cubes.Subtypes
together. Each fresh process reported 89, 138 and 24 definitions, with
byte-identical stdout. Alternate order and discard the warmup pair.
Other checks ran concurrently. [Eight pairs](pairs.csv) measured with
`/usr/bin/time -lp` gave these medians.

| Build | Wall s | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| 4cf6574e | 3.38 | 2.70 | 187,760,640 | 18,696,444,087.5 |
| Candidate | 3.23 | 2.70 | 187,277,312 | 18,677,281,700 |

User time was unchanged. The 4.4% wall-time difference was smaller
than the variation between rounds.
