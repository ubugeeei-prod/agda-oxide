# The triangle identity for currying

[Decision 1402](../../../decisions/1402_curried_transport.md) · [Addition](additions.txt) · [Cumulative inventory](checked.txt)

On [Cubical f92da774](https://github.com/agda/cubical/tree/f92da774dd687f717fd0db4e095768e1b73c7a8f),
`Currying.agda` adds one file to the [previous 812](../2026_12_14_universe_lines/checked.txt)
for **813 of 1,257 (64.68%)**. Set ROOT to the unmodified library root.

```sh
ag2o check --jobs 1 --diagnostics compact --eval-mode reference \
  --include "$ROOT" "$ROOT/Cubical/Categories/Instances/Functors/Currying.agda"
```

The baseline at `32a613bd` rejected line 132, column 51. With the new
transport rules, reference, cached, native and projection all checked
46 definitions. The reference run took 9.25 CPU seconds, retired
79,617,641,841 instructions and used 673,398,784 bytes maximum RSS.
Agda 2.8.0 also accepted the original module with the library options.

In the [native tests](../../../../agda-oxide/semantics/elab/driver/elab_test.ml),
both projections checked at the given face. A different source action,
a different pair and a dropped transport each gave a type error.
The two positive and three negative results agree with Agda 2.8.0
with `--double-check` and all four evaluators. In the specification,
replacing either extent by false or changing the argument of the
target action broke the proof in Agda and all four prototype modes.

## Equal work

Use lines 1–122 of Currying as `prefix.agda`, replacing the initial
blank line by `{-# OPTIONS --safe --cubical --no-import-sorts --guardedness -WnoUnsupportedIndexedMatch #-}`
and changing the module name to `prefix`. Run the same command with
this input and `/usr/bin/time -lp`. Both builds used the workspace
OxCaml on an Apple M2 Max and printed identical results for all 38
definitions. Rows follow execution order.

| Build | User seconds | Instructions | Maximum RSS in bytes |
| --- | ---: | ---: | ---: |
| 1206edf7 | 8.97 | 79,323,323,584 | 780,763,136 |
| With transport rules | 8.23 | 79,315,238,922 | 780,713,984 |
| With transport rules | 8.00 | 79,339,010,923 | 780,451,840 |
| 1206edf7 | 8.42 | 79,330,767,878 | 780,386,304 |

The instruction ranges overlap. Concurrent checks varied during
sampling and these timings do not establish a speedup.
