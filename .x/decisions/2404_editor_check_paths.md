# Verify editor destinations on the build platform

The package verification run on macOS reached the CLI integration tests
and failed when comparing the Neovim manifest with a Linux path. The
simulated reader supplies an empty environment, but the build still
selects its own platform through Editor_assets.system.

Assert the documented Application Support paths for both the manifest
and the VS Code settings on macOS. Keep the Linux expectations and the
Neovim package location unchanged. The [path tests](../../agda-oxide/editors/setup/host_paths_test.ml)
exercise individual platform rules independently of the build host.
This changes only test expectations. The same macOS checkout passed
`./x check` with the two expectations corrected.
