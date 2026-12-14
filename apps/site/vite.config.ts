import { cpSync, existsSync, mkdirSync } from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { brandApp, brandPublic, designNotices } from "@ag2o/brand/site";
import { writePages } from "@ag2o/docs/markdown_pages";
import { defineConfig } from "vite-plus";
import { layoutLandingPage } from "./landing";

// The landing page at the site root, and the assembly of the one static site:
// the brand's public files at the root, every other app's build in its own
// directory, and the notices of everything the site ships in licenses/. Each
// app is built first; `pnpm -r build` orders them by this package's
// dependencies.
const apps = ["docs", "tutorial", "playground", "editor", "agda_demo"] as const;
const opam =
  process.env.OPAM_SWITCH_PREFIX ?? fileURLToPath(new URL("../../_opam/", import.meta.url));
const monaco = new URL("../playground/node_modules/monaco-editor/", import.meta.url);
const root = fileURLToPath(new URL(".", import.meta.url));
const content = join(root, "content");

export default defineConfig({
  ...brandApp(""),
  root,
  test: { include: ["*_test.ts"] },
  // The landing page's source is built from content/index.md.
  fmt: { ignorePatterns: ["index.html"] },
  lint: { options: { typeAware: true, typeCheck: true } },
  plugins: [
    {
      name: "ag2o-landing-page",
      async buildStart() {
        await writePages(content, root);
      },
      configureServer(server) {
        server.watcher.add(content);
        server.watcher.on("all", (_, file) => {
          if (!file.startsWith(content)) return;
          void writePages(content, root).then(
            () => server.ws.send({ type: "full-reload" }),
            (error: unknown) => server.config.logger.error(String(error)),
          );
        });
      },
      transformIndexHtml: { order: "pre", handler: layoutLandingPage },
    },
    {
      name: "ag2o-site-assembly",
      apply: "build",
      writeBundle({ dir }) {
        if (!dir) throw new Error("The site build requires an output directory");
        for (const app of apps) {
          const built = fileURLToPath(new URL(`../${app}/dist/`, import.meta.url));
          if (!existsSync(join(built, "index.html"))) {
            throw new Error(`Build apps/${app} before assembling the site`);
          }
          cpSync(built, join(dir, app), { recursive: true });
        }
        const licenses = join(dir, "licenses");
        mkdirSync(licenses, { recursive: true });
        cpSync(new URL("../../LICENSE", import.meta.url), join(licenses, "agx.txt"));
        cpSync(new URL("LICENSE", monaco), join(licenses, "monaco.txt"));
        cpSync(new URL("ThirdPartyNotices.txt", monaco), join(licenses, "monaco_third_party.txt"));
        for (const [source, notice] of designNotices) {
          cpSync(join(brandPublic, source), join(licenses, notice));
        }
        cpSync(
          join(opam, "doc", "wasm_of_ocaml-compiler", "LICENSE"),
          join(licenses, "wasm_of_ocaml.txt"),
        );
      },
    },
  ],
});
