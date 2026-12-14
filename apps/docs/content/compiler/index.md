---
title: Compiler and proofs
description: Run Agda functions with the Ag2O JIT, compile them ahead of time with Cranelift, and read the proofs beside the compiler.
---

# Compiler and proofs

Ag<span class="formula-index">2</span>O runs a checked Agda function on natural numbers with
a just-in-time compiler, or compiles it ahead of time into an executable.

## Run a function {#run}

Save this function as `cases.agda`. It returns 7 at zero and squares the
predecessor of a positive input.

```agda
module cases where
import Agda.Builtin.Nat as N

main : N.Nat → N.Nat
main N.zero = 7
main (N.suc n) = N._*_ n n
```

The
[JIT](https://github.com/ubugeeei-prod/agda-oxide/tree/main/agda-oxide/semantics/jit/runtime)
compiles the function once for a batch. The
[Cranelift AOT compiler](https://github.com/ubugeeei-prod/agda-oxide/tree/main/agda-oxide/aot)
produces an executable you can reuse with new inputs. Run these commands locally with
`ag2o` and a C linker on your path.

```console
$ ag2o run --nat 0,2,7 cases.agda
7
1
36
$ ag2o build --nat -o cases cases.agda
$ ./cases 0,2,7
7
1
36
```

To inspect the generated function, run `ag2o dump clif --nat cases.agda`. For a
closed Boolean or natural `main`, omit `--nat`.

## Recursion {#recursion}

Both backends compile
[direct Fibonacci](https://github.com/ubugeeei-prod/agda-oxide/blob/main/agda-oxide/semantics/jit/runtime/README.md#two-preceding-answers)
by keeping the last two answers. Computing `fib 90` takes 89 steps. See also
[tail recursion](https://github.com/ubugeeei-prod/agda-oxide/blob/main/agda-oxide/semantics/jit/runtime/README.md#runtime-tail-calls)
and
[primitive recursion for factorial](https://github.com/ubugeeei-prod/agda-oxide/blob/main/agda-oxide/semantics/jit/runtime/README.md#primitive-recursion). A recursive helper can keep
[a fixed base while the exponent decreases](https://github.com/ubugeeei-prod/agda-oxide/blob/main/agda-oxide/semantics/jit/runtime/README.md#fixed-parameters). It can also
[sum a progression such as 2, 5, 8, …](https://github.com/ubugeeei-prod/agda-oxide/blob/main/agda-oxide/semantics/jit/runtime/README.md#advancing-parameters)
by increasing one argument by three while counting down another.

Each input allows up to 4,096 recursive steps. If any input exceeds the limit, the program
exits with status 3 before printing any results.

## Specifications and proofs {#proofs}

Individual components have colocated Agda specifications and proofs.
[Read a lowering proof](https://github.com/ubugeeei-prod/agda-oxide/blob/main/agda-oxide/aot/lower.agda)
or see the [library compatibility results](../progress/index.md). End-to-end verification
remains open.
