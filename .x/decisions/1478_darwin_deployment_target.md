# 1478 Key native builds on the Darwin deployment target

On Darwin, add the requested `MACOSX_DEPLOYMENT_TARGET` to Dune's native
OCaml flags when the environment sets it. The assembler already reads that
variable. The corresponding `-ccopt` gives Dune a distinct argument list
for the deployment target while keeping the selected macOS floor and
ordinary link diagnostics. The workspace stanza shares the flags across
nested projects. The generator lives in `.x/dune` so the filtered Nix
bootstrap has the same rule. On Linux and in a system environment without
an explicit deployment target, the generated flags are empty.

At ef64661be on macOS 26.4.1 with Dune 3.22.2 and the pinned OxCaml, a system
build of `lib/json/json.cmxa` produced an archive whose Mach-O object had
`minos 26.0`. A Nix build of `lib/json/json_test.exe` in the same directory
reused that archive and emitted a 26.0 versus 14.0 warning. The archive
hash stayed identical. Both invocations disabled Dune's shared build
cache. A fresh Nix build of the same target took 3.97 s and produced
14.0 objects and a 14.0 executable with no linker warning. The original
full `nix run .#x -- build` in a fresh isolated worktree took 146.14 s and
also emitted no linker warning.

With the new rule, switching in the same build directory produced
`minos 26.0` in the unset environment and `minos 14.0` in Nix with zero
deployment warnings. A substituted Linux value in the OCaml toolchain
configuration produced the same effective flags as the baseline.
The filtered Nix bootstrap built and ran `nix run .#x -- --plan build`.
The full Nix build with the rule completed in 44.79 s in the already
hydrated worktree, with zero linker warnings. This is a warm build
observation. The focused native JSON suite passed all 30 cases.
