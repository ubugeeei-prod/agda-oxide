# Checking path bodies before the case tree specializes their indices

On Apple M5 Pro with pinned release OxCaml, compare 0f764f5ed (idbase)
with the [path clause change](../../../decisions/2325_path_index.md)
(idnew). From Cubical f92da774 run each root as a fresh process under
`/usr/bin/time -lp ag2o check --jobs 1 --include . --diagnostics compact FILE`.
Properties is HITs/PropositionalTruncation/Properties, Base is
HITs/SphereBouquet/Base and GroupPath is Algebra/Group/GroupPath, each
under Cubical with extension .agda. Outputs compared byte for byte.

| Root | User CPU change | Peak RSS change | Instructions change |
| --- | ---: | ---: | ---: |
| Properties | +1.45%, 0% | +0.53%, +0.55% | +0.02%, +0.36% |
| Base | −0.33%, +0.69% | −5.10%, −5.14% | +0.85%, +0.89% |
| GroupPath | +15.15%, +14.52% | +2.11%, +1.86% | +0.26%, +0.29% |

Each pair compares arithmetic means within the [first](first.tsv) and
[reversed](reverse.tsv) four-run sequences. The first overlapped tests.
The reverse Base control includes a wall interruption of about 900 s.
GroupPath used more CPU in both samples, with varying host load and
a much smaller increase in instruction count. No speedup claimed.

## GroupPath follow-up

The [eight-run follow-up](group_path.tsv) used the same two binaries
and command, switching the starting binary after four runs. All eight
outputs matched. Mean user CPU changed from 5.00 to 4.97 seconds (−0.60%).
Instructions rose 0.24% and peak RSS rose 1.96%, consistent with both
earlier samples. The first two CPU increases did not recur. Run 4
includes an interruption of over 900 seconds, so the elapsed figures
cannot establish a speed difference.
