# Bind up to 64 arguments in a runtime natural helper

Keep the unary public entry and its existing native calling convention.
Only the helpers it invokes need more parameters. Retain the direct
unary and binary patterns, including builtin arithmetic. For longer
spines, collect the operands in source order, charge each application
and evaluate each operand once. Reversing the resulting bindings places
the last parameter at index zero. The same checked natural signature
and 64-argument bound apply as for the object compiler.

[The argument model](../../agda-oxide/semantics/jit/runtime/nat_jit.agda) proves that
appending an argument places it first in the environment. The
[executable test](../../agda-oxide/semantics/jit/runtime/nat_jit_test.ml) distinguishes
the first and last positions, checks discarded-argument overflow
and exercises the 64/65 boundary. Runtime branching and recursion
remain outside this straight-line lowering.

For a new positive example use the source below as `weighted.agda`.
The old executable rejected the helper. With the change, all 4,096
results at inputs 0 through 4,095 equalled the input plus 13.

```agda
module weighted where
import Agda.Builtin.Nat as N

combine : N.Nat → N.Nat → N.Nat → N.Nat
combine a b c = N._-_ (N._+_ a (N._*_ 3 b)) c

main : N.Nat → N.Nat
main x = combine x 5 2
```

## Existing batch control

Run the [square example](../../agda-oxide/semantics/jit/runtime/README.md#compiling-a-natural-function-at-runtime)
with `ag2o run --nat INPUTS sample.agda`, where INPUTS contains 0 through
4,095 in decimal, separated by commas. All ten outputs were byte-identical
and matched truncated subtraction of two from the square. Apple Silicon,
workspace OxCaml, fresh CLI processes and `/usr/bin/time -l`. Other jobs
shared this host. Median elapsed time was 0.02 s in both builds. The first
after run took 0.62 s. This experiment shows no clear speed improvement.

| Run | Build | Seconds | Peak RSS bytes | Instructions |
| ---: | --- | ---: | ---: | ---: |
| 1 | before | 0.02 | 12795904 | 135003504 |
| 2 | after | 0.62 | 12730368 | 150514977 |
| 3 | after | 0.02 | 12713984 | 133223804 |
| 4 | before | 0.01 | 12746752 | 133267270 |
| 5 | before | 0.01 | 12763136 | 133301037 |
| 6 | after | 0.01 | 12730368 | 133216879 |
| 7 | after | 0.02 | 12713984 | 133284726 |
| 8 | before | 0.02 | 12746752 | 133292999 |
| 9 | before | 0.02 | 12746752 | 134333209 |
| 10 | after | 0.02 | 12763136 | 135553723 |
