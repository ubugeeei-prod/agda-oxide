# Woset projection profile

Measure 8afeb129 with the pinned OxCaml 5.4.0+ox development build on
Darwin arm64. Run `agx check --jobs 1 --include ROOT FILE` against the
1,339-root Cubical snapshot with the default step limit. Simulation.agda
had SHA-256 `f06ea3ba6452a5d0c4faae0a863c87538fe9b1f253ab4a23f3a0594f056c160f`.
The [reduced input and variants](../../../decisions/0939_woset_projection.md)
use the same library flags. Each row is one fresh process under
`/usr/bin/time -lp`. These are diagnostic samples on a shared machine.

| Input | Exit | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Simulation | 3 | 7.82 | 6.96 | 177111040 | 86620936445 |
| Simulation, larger cache | 3 | 11.24 | 10.34 | 332251136 | 127037766366 |
| First projection | 0 | 0.81 | 0.77 | 150700032 | 7295866203 |
| Second projection | 3 | 5.99 | 5.95 | 197132288 | 72672851431 |
| Postfix second projection | 3 | 5.96 | 5.93 | 197345280 | 72673887678 |

Exit 3 is resource exhaustion. No run raised the budget. The accepted
first projection changes the input and serves only as a control.

On another Simulation run, macOS sample collected 1,524 main thread
samples at 2 ms intervals for four seconds starting about two seconds
after launch. Of these, 975 ended in caml_hash_exn. Eval.rigid_bound's
local go function led to 940 samples via the C call stub alone.

The discarded trial kept the first 256 visits unchanged. Each of 256
hash buckets then held the eight most recently completed values, with
identity comparisons and replacement only after visiting a subtree.
It exhausted the same budget, with higher memory use. All instrumentation
and experimental evaluator changes were removed.
