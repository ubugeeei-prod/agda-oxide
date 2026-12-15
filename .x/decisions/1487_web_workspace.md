# Name the browser workspace `web/`

The workspace contains the static site and the browser packages it assembles.
The `web/` name identifies that role independently of the site's domain.
Keep the native executable with the language processor in `agda-oxide/bin/`.

The move updates the Website workflow, the Wasm worker's Dune and Vite paths,
the documentation server command, and the source, proof, and fixture audits.
The pnpm package paths within the workspace still determine site assembly, and
the deployment uses the same public URLs. Earlier decision records retain
the workspace paths they describe.

The renamed workspace passes a frozen pnpm install, the package checks,
and all 80 unit tests. `./x --plan docs` resolves both documentation inputs
under `web/docs`.
