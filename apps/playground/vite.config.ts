import { cpSync, createReadStream, existsSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { brandApp, buildCommit } from "@ag2o/brand/site";
import { defineConfig } from "vite-plus";
import { labelsModule, readLabels } from "./src/example_index";

// The playground, mounted at playground/. Its checker runs in a worker whose
// adapter, backend/worker.js, loads the Wasm language server that Dune builds
// from agx_worker.ml; both sit in backend/ beside the page.
const root = fileURLToPath(new URL(".", import.meta.url));
// The examples menu's labels are read from examples/index.md.
const index = join(root, "examples", "index.md");
const labels = join(root, "src", "generated", "example_labels.ts");

async function writeLabels() {
  const source = labelsModule(await readLabels(readFileSync(index, "utf8")));
  if (!existsSync(labels) || readFileSync(labels, "utf8") !== source) writeFileSync(labels, source);
}

const generated = fileURLToPath(new URL("../../_build/default/apps/playground/", import.meta.url));
const backend = [
  [join(root, "backend", "worker.js"), "worker.js"],
  [join(generated, "agx_worker.bc.wasm.js"), "agx_worker.bc.wasm.js"],
  [join(generated, "agx_worker.bc.wasm.assets"), "agx_worker.bc.wasm.assets"],
] as const;

export default defineConfig({
  ...brandApp("playground/"),
  root,
  define: { "import.meta.env.AGX_COMMIT": JSON.stringify(buildCommit()) },
  test: { include: ["src/**/*_test.ts"] },
  fmt: { ignorePatterns: ["src/generated/**"] },
  lint: { options: { typeAware: true, typeCheck: true } },
  plugins: [
    {
      name: "agx-example-labels",
      async buildStart() {
        await writeLabels();
      },
      configureServer(server) {
        server.watcher.add(index);
        server.watcher.on("change", (file) => {
          if (file === index)
            void writeLabels().catch((error: unknown) => server.config.logger.error(String(error)));
        });
      },
    },
    {
      name: "agx-wasm-backend",
      // The development server serves the worker from the source and the
      // build directory, so the page checks code there too.
      configureServer(server) {
        server.middlewares.use("/backend/", (request, response, next) => {
          const name = decodeURIComponent((request.url ?? "").split("?")[0]).replace(/^\//, "");
          const entry = backend.find(
            ([, served]) => name === served || name.startsWith(`${served}/`),
          );
          const file = entry && join(entry[0], name.slice(entry[1].length));
          if (!file || !existsSync(file)) return next();
          if (file.endsWith(".js")) response.setHeader("Content-Type", "text/javascript");
          if (file.endsWith(".wasm")) response.setHeader("Content-Type", "application/wasm");
          createReadStream(file).pipe(response);
        });
      },
      writeBundle({ dir }) {
        if (!dir) throw new Error("The playground build requires an output directory");
        for (const [source, served] of backend) {
          cpSync(source, join(dir, "backend", served), { recursive: true });
        }
      },
    },
  ],
});
