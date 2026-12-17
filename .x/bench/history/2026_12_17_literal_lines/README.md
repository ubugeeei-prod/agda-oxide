# Literal path points

Compare c4981dfbb (base20m) with [literal
lines](../../../decisions/2383_literal_lines.md) on that revision
(line20n). Use pinned OxCaml, release profile, M5 Pro, fresh processes
in ABBA order. From Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f
run `/usr/bin/time -lp ag2o check --jobs 1 --include . --diagnostics
compact Cubical/PATH.agda`. Both builds returned identical successful
output on the controls.

| Root | Elapsed | User CPU | Max RSS | Instructions |
| --- | ---: | ---: | ---: | ---: |
| HITs.Torus.Base | −7.54% | −0.49% | −0.12% | −0.19% |
| Data.Nat.Properties | −18.18% | −4.88% | −0.44% | −0.27% |

These are mean changes over two [samples](runs.tsv) per build and
root on a shared machine. The second changed Torus run took longer
than both baseline runs in elapsed and user time. No general timing
conclusion follows. In the isolated four-definition transport example
with a natural zero endpoint, all four modes accepted at 1,002 steps
and reported resource exhaustion at 1,001.
