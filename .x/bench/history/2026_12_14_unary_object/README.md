# Running a compiled natural function

On Apple Silicon with the pinned OxCaml compiler, use the
[unary example](../../../../agda-oxide/aot/README.md#runtime-natural-inputs)
and decimal inputs 0 through 4095 in order. Compare
`ag2o run --nat INPUTS cases.agda` with `./cases INPUTS` using
`/usr/bin/time -lp` and redirect both outputs to regular files.
One warmup and five consecutive pairs all produced identical 4,096-line
outputs. SHA-256 was
`597d29369e1fc28abaad2c3a9b580ad2d32a5e211ff2cac4cbf0248d86acc1d7`.

| Process | Median retired instructions | Median peak RSS bytes |
| --- | ---: | ---: |
| Check, JIT compile and run | 134,431,771 | 12,943,360 |
| Run the linked executable | 17,512,462 | 1,409,024 |

The linked executable reuses work. A separate invocation of
`ag2o build --nat -o cases cases.agda` used 137,654,928 retired instructions
and 38,043,648 bytes peak RSS as reported for that process. It took
0.09 seconds including the host linker. The unary object occupied 472
bytes and the executable 33,864 bytes. These process measurements do not
isolate the speed of the arithmetic or account for the linker as a
separate process. The timer rounded some execution times to zero.

[Design and limits](../../../decisions/1177_unary_object.md)
