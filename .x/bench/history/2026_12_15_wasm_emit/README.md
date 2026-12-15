# Wasm module emission after separating the runtime

The [probe](emit_probe.ml) prepares four Playground programs once per
process. Each round emits each program twice, first with JavaScript
strings and a name section, then with owned strings and no name section.
Both builds export the same definitions.
The probe writes the complete `Wasm_emit.output` for each job before timing
and checks it again afterward. All eight files matched byte for byte across
builds, including the module, record descriptors and host glue.

Both binaries used the pinned OxCaml 5.4.0+ox on an Apple M5 Pro, Dune
profile `wasm` and `-O3`. The control used the emitter at `db5a2373d`.
The candidate changed only the emitter and its Dune module list. Each
process warmed up for ten rounds and ran a full major collection before
the timed batch. The [ten pairs](samples.csv) reverse order on even pairs.
Each row covers 60 rounds (480 calls). `Sys.time` measures process CPU
time and `Gc.allocated_bytes` counts heap allocation. These measurements
exclude type checking, lowering, file output and execution in the host.

| Metric per batch | Control | Split |
| --- | ---: | ---: |
| Median CPU seconds | 1.304768 | 1.283741 |
| Allocated bytes, every sample | 1,326,361,040 | 1,326,268,880 |

The median paired CPU change was −1.20%. Pairs ranged from −18.91% to
+7.73% under concurrent machine load, too variable to claim a speedup.
The [initial split](initial.csv) retained a redundant constant table in
the lowering context. It allocated 1,088 bytes more per round than the
control. Keeping the ordered initializers alone saved 1,536 bytes per
round against the control.

## Reproduce

Build the probe with the same source and Dune stanza in both trees.
Run each binary in a fresh process, with a separate existing output
directory for each version. Compare the directories byte for byte with
`diff -rq`. From the repository root, the candidate invocation is

```sh
rtk proxy mkdir -p .tools/emit_output
rtk proxy opam exec --switch=. -- dune exec -j 1 --profile wasm \
  .x/bench/history/2026_12_15_wasm_emit/emit_probe.exe -- \
  .tools/emit_output 60 \
  web/playground/examples/01_foundations/typed_formatting.agda \
  web/playground/examples/06_languages_and_automata/json_parser.agda \
  web/playground/examples/08_semantics_and_compilers/js_interpreter.agda \
  web/playground/examples/14_solvers_and_optimization/smt_solver.agda
```
