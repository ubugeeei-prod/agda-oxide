# Prepare web build artifacts before publishing

The command dispatcher now runs the shared JavaScript and WebAssembly
compilation path through `compile_web`. That function checks the source,
collects foreign pragmas from the root and observed imports in the existing
order, lowers the checked program, and produces the selected target's files.
`wasm_artifacts` owns the WebAssembly export mapping, host glue, and declarations.

The dispatcher publishes the resulting bytes with one `Cli_io.write_files`
request. The executable root still owns the filesystem operations and their
cleanup. Compilation failures stay in the command's diagnostic path, and
publication failures stay in the I/O path.

Against `4d238bedf`, both targets compiled `ffi_js.hello` with an explicit
`main` export. All five generated files matched byte for byte. Both generated
programs printed the same four lines in Node 24.22.2. A missing WebAssembly
export returned status 1 with the same diagnostic and no output file.
A missing JavaScript output directory returned status 4, with matching
diagnostics after normalizing the generated temporary filename.
