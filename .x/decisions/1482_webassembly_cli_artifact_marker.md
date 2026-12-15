# Mark WebAssembly outputs for CLI cleanup

`ag2o build --target wasm` emits a module, a JavaScript host module, and a
declaration. The host module uses the existing generated JavaScript header,
after the trusted binding list when the host imports any bindings.
The binary starts with a custom section named `ag2o.cli`, before the type
section. [WebAssembly custom sections](https://webassembly.github.io/spec/core/binary/modules.html#binary-customsec)
carry metadata without changing the module's execution.

The executable can identify the marker from the same bounded prefix it
already reads for JavaScript and declarations. The existing Git index and
regular-file checks apply to all three outputs. WebAssembly library callers
choose whether to add the section, and CLI cleanup requires it for binaries.

The scratch directory test compiles an actual module and exercises preview
and cleanup of the binary and its companions. It also checks that an
unmarked binary, JavaScript saved with a `.wasm` extension, and an older host
module stay in place.

The committed demo snapshot now contains the eleven bytes of the `ag2o.cli`
custom section and the generated host header. Removing that section yields
the previous Wasm bytes. Node 24.22.2 instantiated the regenerated module
through its host module and exposed both demo exports.
