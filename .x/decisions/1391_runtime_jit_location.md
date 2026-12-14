# Keep both JIT implementations under semantics

[Decision 1394](1394_jit_package.md) supersedes this layout and its
public library names.

Place [EvalJIT](../../agda-oxide/jit/eval/README.md) and
[RuntimeJIT](../../agda-oxide/jit/runtime/README.md) side by
side in `agda-oxide/semantics/jit/`. The directories identify the
[consumer of each result](1390_jit_responsibilities.md). Move runtime
sources, interfaces, tests and Agda specifications together. The ordinary
evaluator stays in `semantics/core/` and object emission stays in `aot/`.

Keep the [runtime package](../../agda-oxide/jit/runtime/dune)
independent. The CLI, AOT tests and benchmarks can continue using
`agx-jit`, `agx-jit.natural` and `agx-jit.erased`. The natural sublibrary
retains its Cranelift dependency. The checker and `agx-semantics.eval_jit`
gain no dependency on that backend. Update links to current sources
while preserving the paths used by revision-specific trials.

The generated META, Dune package description and install manifest match
the ones at `8b952541` byte for byte. All 139 runtime test cases passed.
The workspace check discovered and rechecked the four moved Agda files.
A unary square run at inputs 0, 2 and 7 returned 0, 4 and 49. These
checks cover the move. Sharing additional code remains conditional on
the two consumers having the same contract.
