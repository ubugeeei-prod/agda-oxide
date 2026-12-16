# Source checking

Compose scanning, layout-aware parsing, and elaboration in memory. A successful
report retains the syntax tree and the checked session. Failures retain byte
origins and distinguish lexical, syntax, typing, and resource errors. A failure
inside an imported module names that module's file.

Imports resolve through the caller's loader first and then through the embedded
builtin library. Without a loader no file is read, so in-memory callers such as
the language server can only import builtin modules. The command-line tool
supplies a loader over the module root and include directories.

Unsolved goals never become successful modules. A proof-search callback may
propose a term for a goal, but the elaborator accepts it only after its kernel
checker confirms the type. Source bytes and kernel steps have separate limits;
exhausting either is a resource diagnostic, not a typing result.

The safe outcome model distinguishes checked results from failures. It is not a
refinement of the source pipeline or a proof of full Agda compatibility.

[`Owning_library`](owning_library.mli) finds the `.agda-lib` file that owns a
module and the include directories that it and its `depend:` libraries name,
from directory listings and file contents that the caller reads. `ag2o check`
and the language server both resolve libraries through it, so a module has the
same flags and imports in the terminal and in the editor.
[`owning_library.agda`](owning_library.agda) models the resulting search
order: library include directories before explicit ones.
