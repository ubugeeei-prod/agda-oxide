# Evaluator modules and quotation allocation

[Decision 1612](../../../decisions/1612_eval_modules.md) · [Evaluator](../../../../agda-oxide/semantics/core/eval/eval.ml)

Compare the implementation at `74809383b` to the same tree with the
evaluator split. Pin OxCaml 5.4.0-ox9 and Dune 3.22.2. Use the release
profile, one build job and `-O3 -zero-alloc-check all` for the evaluator.
Run one process at a time on a shared Apple M5 Pro with macOS 26.4.1.
Discard one warmup pair and alternate the first implementation. Report
median changes within pairs. Positive numbers mean higher cost.

## Checking the evaluation specification

Keep the original `agda-oxide/semantics/core/eval.agda` and its import
`unify.agda` fixed from the baseline tree. Preload those sources and
provide the same loader to `Check.run` with safe mode enabled. Warm each
mode once in its process, collect a full major cycle and measure one fresh
check with `Sys.time` and `Gc.allocated_bytes`. Compare declaration counts,
remaining steps and warnings in [eight pairs per mode](paired.csv).
All checks accepted 1,196 declarations, retained 99,722,746 steps and
produced zero warnings.

| Mode | Median CPU ms before → after | CPU change | Slower pairs | Bytes before → after |
| --- | ---: | ---: | ---: | ---: |
| Reference | 175.09 → 172.97 | −2.60% | 3 | 262,410,904 → 259,303,408 |
| Cached | 175.51 → 175.18 | −1.83% | 3 | 262,439,592 → 259,332,096 |
| Native | 176.58 → 178.14 | +0.67% | 5 | 262,439,640 → 259,332,144 |
| Projection | 186.66 → 178.19 | −2.82% | 1 | 262,676,272 → 259,568,776 |

The first split added 512,600 bytes per check in all four modes.
Sampling allocations with `Gc.Memprof` at 0.005 samples per word showed
seven-word closures in the constructor and level branches of shared
readback. Traversing constructor fields directly and handling empty atom
lists before creating a callback saved 3,107,496 bytes per check compared
with the original implementation. In the six existing allocation tests,
100,000 calls each still measured 80 bytes including counter overhead.

## Command-line controls

Use `ag2o check --jobs 1 --diagnostics compact --color never --no-libraries`
and include the input directories. Run the fixed specification, repeat
with `--max-steps 150000`, check `Data/Nat/Properties.agda` in the
[standard library v2.4](https://github.com/agda/agda-stdlib/tree/2a5a0dec0a3cb5c87468ce101388a513d39dbf10/src)
and reject a 33-byte `Invalid.agda` containing
`module Invalid where\n\xff\r\n{- broken`. Compare exit status and both
output streams byte for byte in every pair. Use macOS `time -lp` for
retired instructions and peak RSS. Record child process CPU time and
elapsed time around process creation and completion.

| Input | Exit | Wall | CPU | Instructions | Peak RSS |
| --- | ---: | ---: | ---: | ---: | ---: |
| Evaluation specification | 0 | +0.25% | +0.00% | +2.24% | +1.57% |
| Step limit | 3 | −1.61% | +2.08% | +2.47% | +0.67% |
| Natural number properties | 0 | +1.09% | +2.38% | +1.70% | +0.36% |
| Malformed input | 1 | +3.63% | +2.80% | +0.67% | +2.52% |

The [first split](initial.csv) used eight pairs and increased retired
instructions by 1.41% on the specification and 1.56% on natural number
properties. [Twelve pairs after the readback change](quoted.csv) produced
the table above. The lower managed allocation did not translate into
lower peak RSS. Wall time was noisy and the instruction increase persisted.
The timed build predates the final Agda keyword rename, interface
packaging, allocation annotations and test integration on newer trunk.
