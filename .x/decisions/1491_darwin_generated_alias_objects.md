# 1491 Rebuild Darwin alias objects when the deployment target changes

Dune 3.22.2 compiles generated library and executable alias modules with
its default flags. The workspace flags from [decision
1478](1478_darwin_deployment_target.md) key authored native compilations,
but a system build can still leave alias objects at the host deployment
target. The linker reports those objects when Nix targets an older macOS.

For an explicit Darwin deployment target, `x` prepends a directory of
symlinks to the local switch's OCaml compiler tools after `opam exec`
sets up the environment. The target keys the compiler path in Dune's
actions, including generated aliases. The existing workspace flags and
linker diagnostics still apply. Plans, non-Darwin hosts, and invocations
without a local switch keep their existing command paths. The Website
workflow's Linux Wasm build invokes opam and Dune directly.

A library with a private module reproduced the warning on macOS 26.4.1
using pinned Dune and OxCaml with the shared cache disabled. A system
build produced `facade__.o` at `minos 26.0`. Rebuilding in the same Dune
directory under the Nix macOS 14.4 SDK with the previous launcher warned
that this object targeted 26.0 while the link targeted 14.0. With the new
Nix launcher, the object and executable both reported `minos 14.0`, no
linker warning was emitted, and the executable printed the same result.
The next build kept the alias object's inode and modification time and
completed its build phase in 0.07 s. The system launcher also passed the
same target transition in a workspace path containing spaces.

The launcher and shell bootstrap tests passed 19 and 4 cases. The filtered
Nix app preserved the build, check, and pinned setup plans.
