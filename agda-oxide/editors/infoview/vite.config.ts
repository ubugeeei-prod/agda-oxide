import { fileURLToPath } from "node:url";
import { defineConfig } from "vite-plus";

// The infoview, built into dist/ with fixed names: ag2o embeds index.html,
// infoview.js and infoview.css in its binary, and editor hosts load the
// script and stylesheet from there. demo.html adds a host that plays the
// editor and the server, for the browser tests.
const root = fileURLToPath(new URL(".", import.meta.url));

export default defineConfig({
  root,
  base: "./",
  publicDir: false,
  build: {
    outDir: "dist",
    emptyOutDir: true,
    target: "es2022",
    modulePreload: false,
    rolldownOptions: {
      input: { index: `${root}index.html`, demo: `${root}demo.html` },
      output: {
        entryFileNames: "[name].js",
        // Both pages share the infoview, which becomes its own chunk.
        chunkFileNames: (chunk) => (chunk.name === "main" ? "infoview.js" : "[name].js"),
        assetFileNames: (asset) =>
          asset.names.some((name) => name.startsWith("demo"))
            ? "demo[extname]"
            : "infoview[extname]",
      },
    },
  },
  test: { include: ["src/**/*_test.ts"] },
  fmt: { ignorePatterns: ["dist/**"] },
  lint: {
    ignorePatterns: ["dist/**"],
    options: { typeAware: true, typeCheck: true },
  },
});
