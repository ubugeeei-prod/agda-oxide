# Preserve shared interfaces during upstream Agda smoke checks

The upstream Agda oracle runs the pinned fixture entrypoints in one
checkout. The entrypoint for CALF enables `--prop` and `--guardedness`
while importing the standard library. Agda compares the effective
typechecking options to the options recorded in an interface and rebuilds
the interface when they differ. In
[CI run 49466261680](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49466261680),
CALF rechecked 269 standard-library sources. The next entrypoint,
ps-lenses, rechecked 193 of those same sources under its default options.

Run manifest entries that explicitly enable `--prop` after the other
entries. The relative order within each group follows the manifest.
Every entrypoint keeps its own include directories and options. CI
continues to use the same job, invocation, and artifact.

## Measurement

With the repository-pinned Agda 2.8.0 on an Apple M5 Pro, check
`Data.Nat.Properties` and `Data.List.Properties` in the pinned standard
library using its default options. Clone the source and resulting
interface tree into two separate directories with clean checkouts of
CALF and ps-lenses. Run each pair serially from its own directory,
starting both trials together. Use the manifest arguments with the
fixture paths adjusted to the trial directory. The table reports each
child's raw wall time and the number of Agda `Checking` lines.

| Trial | Entry order | Wall seconds | Source checks |
| --- | --- | ---: | ---: |
| Original | CALF first | 210.506385 | 273 |
| Original | ps-lenses second | 132.858459 | 232 |
| Reordered | ps-lenses first | 79.153448 | 80 |
| Reordered | CALF second | 190.774383 | 273 |

The paired totals were 343.365 s and 269.928 s, a 21.4% reduction. Both
trials ran the same two commands with the same argument vectors and exit
codes. The two seed checks plus each trial produced the same 560 unique
diagnostic headers after normalizing the trial directory in paths.
Agda's per-command progress and warning repetition depend on interface
reuse. The source-check counts distinguish the saved work from shared
host load in this single wall-time pair.

The runner audit matched all 43 manifest commands against their recorded
argument vectors and successful outcomes. It replayed those responses and
checked the remaining 2,020 invocations with real Agda 2.8.0. Every
argument vector and exit status matched the full cold baseline, and the
reported outcomes matched after accounting for the order of manifest
entries. The verifier's native tests and formatting checks also passed.
