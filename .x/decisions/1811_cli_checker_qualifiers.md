# Qualify calls in the CLI, checker and HIR dump

Use short aliases within each component, such as `Io` and `Request` in
the CLI and `Output` in the HIR dump. Use the component name in PascalCase
for calls across components, such as `NatJit.prepare`. Keep the aliases
near their first use so a reader of the entry point can find the backend
dependencies next to the commands that invoke them.

A type annotation on the console, reader or kernel state gives the record
fields their meaning once. Keep function calls qualified, including the
calls that rely on allocation contracts. This leaves installed module
names, public signatures and the standard library paths intact.

The CLI catches `Json_rpc.Framing_error` by its original path. The
production I/O audit reserves an alias of the whole framing module for
the process root. Test registration calls still name their source files.

## Verification

With pinned OxCaml 5.4.0+ox on macOS arm64 at `666622c2a`, both builds
passed the same 209 cases in the `bin`, `semantics/check` and
`semantics/dump` Dune test aliases. The four evaluation modes and five
HIR dumps from [decision 1791](1791_check_term_eval.md) produced
byte-identical outputs. The production I/O and 666-line audits passed.

The ten changed production modules had identical instruction bytes
in their object files (`otool -t`). The text relocations (`otool -rv`)
matched after removing source coordinates from compiler-generated
labels. Source positions and some local symbol names changed.
