# Clean marked CLI outputs

`ag2o clean` inspects the current directory for regular JavaScript and
TypeScript declaration files with headers from the Ag2O emitters. The
WebAssembly declaration is identifiable by its generated header and
import declaration. Ag2O checks and language-server sessions keep their
caches in memory. Raw native and WebAssembly outputs lack these markers.

Directory enumeration is bounded at 65,536 entries, and candidate headers
are read at most 4 KiB at a time. In a Git worktree, a bounded index read
protects tracked paths and their filesystem identities, including aliases on
case-folding filesystems. Cleanup needs that read to succeed before deleting
files. At deletion time the executable checks the regular file's identity
and metadata again. Relative names come from directory entries, so deletion
does not traverse directory or file symlinks.

The typed CLI request supports a dry run over the same selection. Tests
build real JavaScript and WebAssembly outputs in scratch directories and
exercise preview, repeated cleanup, tracked files, a Git index override,
an unavailable Git executable, and an outside symlink target.
