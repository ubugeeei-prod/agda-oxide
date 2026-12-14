# 1368: Split the website into apps of one pnpm workspace

`apps/website` was one Vite build for every page: the landing page, the
documentation, the tutorial, the playground and the Agda demos. Lanes that
work on one page collided in its configuration, its tests and its shared
directories. The owner asked for separate apps without changing any URL.

## Decision

- `apps/` is one pnpm workspace (`apps/package.json`,
  `apps/pnpm-workspace.yaml`, one lockfile) of seven packages:

  | Package | Directory | Served at |
  | --- | --- | --- |
  | `@ag2o/brand` | `apps/brand` | `/design/`, `/images/`, `/favicon.svg` |
  | `@ag2o/site` | `apps/site` | `/`, and the assembly of the others |
  | `@ag2o/docs` | `apps/docs` | `/docs/` |
  | `@ag2o/tutorial` | `apps/tutorial` | `/tutorial/` |
  | `@ag2o/playground` | `apps/playground` | `/playground/` |
  | `@ag2o/editor` | `apps/editor` | `/editor/` |
  | `@ag2o/agda_demo` | `apps/agda_demo` | `/agda_demo/` |

  The owner chose the name brand. Files moved with `git mv`.
- Each app has its own Vite configuration, `check`, unit tests where it has
  any, and a Playwright project in `apps/playwright.config.js`. The root
  scripts run them in every app; `pnpm -r build` builds `site` last because
  it depends on the others, and its build copies each app's `dist/` into its
  own directory, the brand's public files to the root, and the notices to
  `licenses/`. The browser tests run against that assembled directory.
- `brand` owns the design handoff, the images, `folio.css`, the code palette,
  the static code renderer, the shell tokenizer, the build-time colouring of
  code blocks, the copy buttons, and `site.ts`. The other apps import its
  modules as `@ag2o/brand/…`; the tutorial imports the playground's checker
  and editor as `@ag2o/playground/…`. The apps' Vite configurations load
  brand modules through Node, so the brand's relative imports carry their
  `.ts` extensions.
- Every app builds with a relative base. The brand's public files are copied
  once, into the root; `brandApp(mount)` gives an app the brand's public
  directory and, through Vite's `renderBuiltUrl`, points a page mounted at
  `docs/` or deeper back to them through the right number of parent
  directories. Pages keep writing `/design/…`, `/images/…` and
  `/favicon.svg`.
- The playground's worker adapter moved from the shared public directory to
  `apps/playground/backend/worker.js`; the build copies it and the Wasm
  assets to `backend/`, and the development server serves them from there.
- Dune follows pnpm's links to workspace packages, which made it read each
  app's `dune` file again below another app's `node_modules`. `apps/dune`
  and each app's `dune` file exclude `node_modules`.
- The worker target is `apps/playground/agx_worker.bc.wasm.js`, the examples
  are `apps/playground/examples`, and the demo rules are in
  `apps/agda_demo/dune`. The fixture rules, the JavaScript conformance
  inputs, and the Website workflow follow them; the workflow installs, checks,
  tests, builds and assembles in `apps/` and uploads `apps/site/dist`.
- The naming and dependency audits now cover `apps`. They skip
  `node_modules`, `dist`, `test-results` and `playwright-report`, accept
  pnpm's lock and workspace files in `apps`, and leave the owner's design
  handoff in `apps/brand/public/design` with its delivered names.

## Evidence

- `pnpm check`, `pnpm unit` (65 tests, 3 new for `site.ts`), `pnpm build`
  and all 58 Playwright tests in `apps/`, with the Dune runtests of
  `apps/playground/examples`, `apps/agda_demo` and `apps/editor`.
- The assembled directory has the same URLs as before: `docs/cli/` links
  `../../design/agda-oxide/styles.css`, `tutorial/` links
  `../design/…`, and the root links `design/…`.
- `verify naming` and `verify dependencies` pass; the workspace audit tests
  cover the new exemptions.
