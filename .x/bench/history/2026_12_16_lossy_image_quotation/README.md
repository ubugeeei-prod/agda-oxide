# Cubical image quotation

[Decision 2213](../../../decisions/2213_lossy_image_quotation.md)
compares A `06bdeb2e61206e468c582f80b1cffe95e205dbb6` and
B, the same checkout with [quote.patch](quote.patch) applied using
`git apply`. The local experimental commit was
`fbb80a6bd452e38163addbe28823c32f110344a9`. Use pinned
OxCaml 5.4.0+ox and build `agda-oxide/bin/agx.exe` with Dune.
The measurements used a shared Apple M2 Max running macOS 26.6.2.
Every process starts fresh with its imports. The host ran unrelated
builds throughout the comparison, so wall times are especially noisy.

Use Cubical `f92da774dd687f717fd0db4e095768e1b73c7a8f` as `ROOT`.
Retain its original library flags. In a scratch copy save lines 1–158
of `Cubical/Algebra/Group/GroupPath.agda` as `gp158.agda` at the root.
Change the module name to `gp158`. Use the same procedure through
line 138 for `gp138.agda` and the name `gp138`.
The SHA-256 values are
`c03b19399f141873533a0ab711fb3c0151a4149d23e6fcbcd209bc8b99daca05`
and `59b0d78fe165d7c7702b1110d31dc2eef4920ddd19c9b0ba52f291f987465aae`
respectively.

```sh
/usr/bin/time -lp "$EXE" check --jobs 1 --diagnostics compact \
  --eval-mode reference --include "$ROOT" "$ROOT/$FILE"
```

## Equal outputs

Use default limits. The first four runs check the original prefix
through `uaCompGroupEquiv`. The next four check the complete
`Cubical/Data/IterativeSets/Sigma.agda`.

| File | Version | Wall s | User s | Max RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| gp158 | A | 71.75 | 16.05 | 387072000 | 133456137438 |
| gp158 | B | 28.66 | 16.44 | 403996672 | 135158883071 |
| gp158 | B | 23.08 | 16.88 | 402391040 | 135206637048 |
| gp158 | A | 15.06 | 14.53 | 386433024 | 133428432469 |
| Sigma | A | 2.06 | 1.79 | 160104448 | 13492511662 |
| Sigma | B | 1.94 | 1.74 | 161644544 | 13467018061 |
| Sigma | B | 1.93 | 1.76 | 161447936 | 13466127118 |
| Sigma | A | 1.93 | 1.73 | 158842880 | 13464860907 |

All four runs of each file reported the same checked module and
definition count. The 114 definitions in gp158 also passed with B in
cached, projection and native modes. Agda 2.8.0 accepted the same file
with `agda --no-default-libraries gp158.agda` from the scratch root.
The original Sigma has 22 definitions.

Comparing means for gp158, B used 1.304% more instructions, 4.251%
more resident memory and 8.960% more user time. For Sigma these
deltas were −0.090%, +1.300% and −0.568%. The apparent 40% wall time
improvement on gp158 reflects contention in the first run.

## Lower budget

For the shorter prefix only, add `--max-steps 40000000`. This is a
diagnostic limit below the normal 100 million steps. Both builds
accept all 110 definitions with default limits.

At 40 million steps A exhausted and B checked the prefix. At 37
million both exhausted. No production budget changed.

## Full GroupPath

Both versions exited 3 with the same resource diagnostic at the
default 100 million steps. The two runs do different amounts of work
before exhaustion, so their times cannot establish a speedup.

| File | Version | Wall s | User s | Max RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| GroupPath | A | 65.25 | 18.72 | 367935488 | 148071401310 |
| GroupPath | B | 15.05 | 14.80 | 409141248 | 153937229989 |

## Other trials

The diagnostic builds logged remaining fuel around `unify_argument`.
Restricting the quotation change to reads outside reusable record
openings left 15,217,707 steps at origin 2648, down from 15,218,499
in B. An experiment that tested only live captures disabled reuse of
completed exact pairs and exhausted even on the shorter prefix.
Restricting liveness to the outer lambda added work to the expensive
comparison. Spacing failed graph probes by their cost left 6,868,767
steps at origin 2648, down from 11,046,803. Comparing copied code
and binder annotations recursively exhausted a 65,536-step graph
probe over a thousand times on the shorter prefix.

A copied-code variant got past the retained `Iso.fun` argument of
the [concrete probe](../2026_12_15_forwarded_paths/README.md). The
next work in partial-element conversion repeatedly quoted a system
before assigning faces. A process guard stopped the probe above
2,150,000 KiB RSS. None of the graph changes was retained.
Neither a prefix nor that probe counts toward package coverage.
