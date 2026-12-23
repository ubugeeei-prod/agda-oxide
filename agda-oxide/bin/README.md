# Ag2O command line

The installed command is `ag2o`. The `agx` alias runs the same executable.

Run `ag2o check FILE...` to check Agda modules in process. Use `-` for standard
input. Imported modules are read from the checked file's module root, from
`--include DIR` directories, and from the builtin library embedded in the
executable. Unsupported syntax, unknown names, and goals fail explicitly. See
[the elaborator](../semantics/elab/README.md) for the implemented language;
this is not yet a full Agda compiler or package checker.

With `--no-libraries`, an explicit include directory containing the input
also constrains the top-level module name. For example, with `--include src`,
`src/M/N.agda` must declare `module M.N where` unless `src/M` is also
an include root. Directories outside the input tree remain available
as import fallbacks. With no containing include, the checked file still
supplies its own module root.

Several files in one request are checked on several domains, up to `--jobs N`
and by default as many as the runtime offers. What is printed, and the file at
which a failing request stops, are the same for every number of domains. With
more than one domain each file has the whole step and source budget to itself,
so the bound on a request is the per-file budget times the number of files;
with `--jobs 1`, or when one of the files is standard input, the files are
checked in turn and share one budget. Parallel file checks keep separate
elaboration sessions. A batch can reuse a checked leading import after
resolving its transitive dependencies and checking their source bytes against
the saved ones. Each file pays the original input bytes and recorded import
steps. See the [checked import decision](../../.x/decisions/0216_parallel_checked_imports.md).

With more than 16 domains each gets a larger minor heap, which saves time and
uses more memory; `OCAMLRUNPARAM=s=…` or a smaller `--jobs` avoids that.

Input uses a reusable byte buffer and the owned text buffer without a temporary
string per read. Defaults bound each file to 16 MiB, aggregate source to
64 MiB, file count to 1024, and shared checking work to one hundred million
steps. Reading verifies EOF even at the exact byte limit. Source checking runs
in the Ag2O process.

Reflection `debugPrint` messages from a successful root check go to stderr
before warnings. For example, `{-# OPTIONS -v0 -v my.tactic:10 #-}` enables
levels through 10 under `my.tactic` and level zero elsewhere. The longest
matching component prefix wins. The default level is one. Messages are
bounded and displayed on one line. JSON mode omits the trace.

Source diagnostics default to the owned rich renderer. Use
`--diagnostics compact` for a single-line, low-token view or
`--diagnostics json` for schema-1 records on stderr. The same byte origins, source owners, and exit codes back every view.
`--color auto|always|never` controls rich ANSI styling; compact and JSON never
contain ANSI. Imported errors show the original imported snapshot without
re-reading it. Lint diagnostics include their proposed edits in the same model.
See [diagnostic rendering](../../lib/diag/README.md) for bounds and the schema.

```sh
ag2o check --diagnostics rich --color always Example.agda
ag2o check --diagnostics compact Example.agda
ag2o lint --diagnostics json Example.agda
```

`ag2o fmt FILE` writes the initial format's output to stdout. `ag2o fmt --check
FILE...` checks without modifying input. `ag2o lint FILE...` reports style issues
and visible goals using the same token origins and formatting fixes. These are
initial rule sets, not a complete pretty-printer or semantic lint.

`ag2o prove FILE...` searches function-body goals using function introduction and
local assumptions. It prints complete candidate source only after the module
checks with those candidates installed. It never modifies the input. Search and
goal budgets are shared across files; `--max-search` controls search work. This
is not yet general application, equality, or metavariable proof search.

`ag2o run FILE` checks one file or `-` and executes the top-level `main` in
the [supported Bool and Nat subset](../jit/runtime/README.md). It prints `true`,
`false`, or a decimal natural followed by a newline. Every successful value
returns status 0. Use `ag2o run --arg false FILE` or `--arg true` to specialize a unary Boolean main, including supported Boolean-indexed result types. For a successor-indexed Nat vector projection, pass the nonempty input with `--vector 7,8,9`.

`ag2o run --nat 1,2,3 FILE` compiles a checked, explicit `Nat → Nat`
`main` once and prints one decimal result per input. A `Nat → Bool`
`main` prints `true` or `false` per input instead. Supply 1 to 4,096
nonnegative decimal machine integers in at most 81,920 bytes. This mode
excludes `--arg` and `--vector`. An overflow rejects the whole batch.
Each input allows up to 4,096 steps shared by
[tail calls](../jit/runtime/README.md#runtime-tail-calls),
[primitive recursion](../jit/runtime/README.md#primitive-recursion) and
[recurrences using two preceding answers](../jit/runtime/README.md#two-preceding-answers).
For example, direct Fibonacci takes 89 steps at input 90.
Exceeding that budget returns status 3 without partial output.
See [supported expressions and fallback](../jit/runtime/README.md#compiling-a-natural-function-at-runtime).

`ag2o check --rewriting FILE` enables rewriting by default in the input and
its imports. A module can opt out with `{-# OPTIONS --no-rewriting #-}`.
Rewriting is incompatible with `--safe`.

`ag2o check --eval-mode cached FILE` enables the Boolean type-family cache.
The `native` mode also compiles hot selections and confirms the selected type
in the evaluator. Use `--eval-mode projection` to specialize constructor splits
whose selected arm returns a function argument or constructor field. The
default is `reference`. These [evaluator modes](../semantics/core/README.md#evaluator-modes)
apply during checking. See [EvalJIT and RuntimeJIT](../README.md#evaljit-and-runtimejit)
for how they relate to `run --nat`.

`ag2o build object FILE` writes the verified host object for the same entry
to standard output. The object exports `agx_entry`, a zero-argument function
returning a signed 64-bit integer. A Boolean result is encoded as zero or one.

`ag2o build -o OUTPUT FILE` links that object into a host executable with
`cc` on `PATH`. The executable prints the same result as `ag2o run FILE`.
Choose a new output path in an existing directory.

`ag2o build --nat -o OUTPUT FILE` compiles a `Nat → Nat` or
`Nat → Bool` main. A program that allocates data runs each input in a
fresh arena of `--arena-bytes N` bytes, a power of two from 16 bytes to
1 GiB and 1 MiB by default, for `run --nat`, `build --nat` and
`build object --nat`. Running out exits with status 3.
Pass a single decimal list to the executable, for example `./cases 0,2,7`.
The same input bounds and overflow behavior apply as for `run --nat`.
`ag2o build object --nat FILE` emits the [unary C ABI](../aot/README.md#runtime-natural-inputs).

Run `ag2o clean` in the output directory to remove generated JavaScript
(`.js` and `.mjs`), TypeScript declarations (`.d.ts` and `.d.mts`), and
WebAssembly modules (`.wasm`) marked by the CLI. The command selects
regular files with a generated header or a CLI artifact section and lists
each removed name. Use `ag2o clean --dry-run` to list the selection.

The scan is limited to the current directory. Git-tracked outputs and
symbolic links are preserved. In a Git worktree with generated outputs,
the command uses `git` from `PATH` to check the index. Existing unmarked
WebAssembly outputs, native executables, and object files have no markers
for cleanup.

`ag2o lsp [--include DIR]... [--no-libraries] [--infoview]` serves the
language server over framed standard input/output. It applies each module's
owning `.agda-lib` file as `ag2o check` does. Open import files are checked against their
editor contents. It shares cached analysis across diagnostics, formatting, and
document symbols. See [the LSP implementation](../lsp/README.md) for
capabilities and bounds. With `--infoview`, or when the editor runs the
command `ag2o.openInfoview`, the session also serves the
[infoview](../editors/infoview/README.md) on `127.0.0.1` and asks the editor
to open it in a browser. [`agx_serve.ml`](agx_serve.ml) owns these streams
and the loopback server's sockets and threads.

`ag2o editor setup` wires the bundled editor clients to this executable.
`ag2o editor doctor` checks the server handshake and the editors.
`update`, `status`, `uninstall` and `list` complete the set.
See [editor setup](../editors/README.md#editor-setup).

`ag2o dump lossless FILE` writes the token tree and concrete syntax.
`ag2o dump hir FILE` writes the checked semantic environment. Both write a
versioned UTF-8 document to stdout. A rejected lossless parse still exposes its
tokens on stdout and reports the diagnostic on stderr with exit status 1. HIR
requires a successful check.

`ag2o dump clif FILE` checks the entire source and lowers its top-level `main`.
It handles the closed Boolean and bounded Nat subsets described in the
[native backend](../aot/README.md). Unsupported entry points produce a
native diagnostic and status 1. The command writes official CLIF for the host
calling convention after Cranelift verifies the lowered function.
Use `ag2o dump clif --nat FILE` to inspect the unary entry emitted by
`build object --nat`, including the argument range check.

All dump commands accept one file or `-`. Resource exhaustion returns status
3 with empty stdout. `--max-dump-bytes N` lowers the 1 MiB output cap.

**Human-readable dumps are for inspection and snapshot review.** The text can
evolve with the renderer. Tool integrations use the typed, in-memory APIs.

The HIR listing puts types on declaration heads and case trees in braced
bodies. `@name`, `#name`, `%0`, and `?0` identify definitions,
constructors, local variables, and metavariables. [HIR dump syntax](../semantics/dump/README.md)

The review workflow covers all three representations.
[Snapshot review](../../lib/snap/README.md)

The CLI composes reusable workflow libraries in this package. Checking,
formatting, linting, proof assistance, and editor requests share syntax and
semantics without depending on CLI argument parsing.

| Component | Public library |
| --- | --- |
| `check` | `agx-semantics.check` |
| `fmt` | `agx-fmt` |
| `lint` | `agx-lint` |
| `prove` | `agx-prove` |
| `workspace` | `agx-workspace` |
| `lsp` | `agx-lsp` |
| `editor` | `agx-editors.setup` |

Exit statuses are 0 success, 1 rejected source or tooling diagnostics, 2 invalid usage or framing, 3 exhausted
resource budget, 4 I/O failure, and 70 internal failure. The safe model proves
that no two outcomes share an exit status, that only an exhausted budget
yields status 3, that the argument parser returns the named files in order,
that status 0 means every named file was accepted, and that naming no file is
a usage error. It does not refine OS input or the entire executable.
