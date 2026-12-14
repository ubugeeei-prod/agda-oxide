# Resolve the website compiler with Binaryen from Nix

The [website build at 32a613bd](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49371524082/job/151947445041)
found wasm-opt 129, then opam rejected conf-binaryen during resolution.
The Ubuntu package database did not know about the Nix installation.
The previous flag skipped installation but kept the availability check.

Use opam's `--no-depexts` only for the website compiler installation.
The same pinned Nix shell supplies Binaryen for the version probe,
package build and worker compilation. Keep all three steps mandatory.
The opam 2.5.1 help describes this flag for a dependency supplied
outside the system package manager.

If the compiler acquires another system dependency, add it to the
environment and keep the cold build as the integration check.
