# Recover the function telescope of a point-free definition

After [decision 1527](1527_native_signature_aliases.md), native admission
accepted a transparent alias for the unary signature. A point-free
definition such as `main : Entry; main = suc` still entered erasure with
zero arguments because its case tree binds none and its written type names
an alias. The JIT and AOT rejected the resulting call. The Wasm export
accepted zero arguments and returned a closure.

For point-free definitions, follow visible nullary aliases to the written
function telescope before computing arity, the erasure mask and the export
type. Charge the existing erasure budget for each alias step and cap the
chain at 1,024 steps. The alias bodies come from the checked view that
respects opacity. A head with active rewrites keeps its original type.

For inputs 0, 2 and 7, Agda 2.8.0 checks reflexivity for 1, 3 and 8.
Native JIT, linked AOT, JavaScript and WebAssembly agree. With Node 24.22.2,
the Wasm export has one argument and its results can be read as builtins.
The erasure regression checks that the runtime argument reaches the
constructor and that the public signature contains the argument and result.

The Erase, JIT, AOT, JavaScript, WebAssembly and standalone JavaScript
conformance aliases pass with lint and formatting. The same-revision
before and after builds of `@web/generated` produced matching SHA-256
digests for all 17 files.
