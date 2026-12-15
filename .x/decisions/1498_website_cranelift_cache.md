# Reuse the Cranelift build when generating website inputs

The site compiles its Agda examples and host modules with the native Ag2O
executable. The first Website build with this step took 108 seconds to install
the Wasm compiler and generate the inputs. Cargo reported 93 seconds building
the native Cranelift bridge and dependencies in that step.
[Website build 49469121650](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49469121650)

Use the same registry and target disks as native CI. They are keyed by runner
architecture, the locked Rust dependencies, and, for compiled objects, the
pinned development toolchain. Cargo remains responsible for rebuilding the
bridge when its sources change; the Website build still generates every web
input from source. The absolute target directory lets Dune reuse the disk
across sandboxes.
