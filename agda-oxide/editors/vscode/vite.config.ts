import { builtinModules } from "node:module";
import { fileURLToPath } from "node:url";
import { defineConfig } from "vite-plus";

// The extension host bundle, dist/out/extension.cjs, with
// vscode-languageclient inlined so the package needs no node_modules, and
// the infoview webview script, dist/out/infoview.js. scripts/package.ts
// assembles both with the manifest and the static contributions into
// dist/extension/. The workspace audits skip dist/.
const root = fileURLToPath(new URL(".", import.meta.url));
const external = new Set([
  "vscode",
  ...builtinModules,
  ...builtinModules.map((name) => `node:${name}`),
]);

function entries(mode: string): Record<string, string> {
  return mode === "e2e"
    ? { e2e: `${root}src/e2e/suite.ts` }
    : { extension: `${root}src/extension.ts`, infoview: `${root}src/webview/infoview.ts` };
}

// `vp build --mode e2e` builds the end-to-end suite alone into dist/e2e/,
// so no chunk is shared with the shipped bundle.
export default defineConfig(({ mode }) => ({
  root,
  // Resolve packages as Node does: vscode-languageclient exports its Node
  // client only under the node condition.
  resolve: { conditions: ["node", "require", "default"], mainFields: ["main"] },
  build: {
    outDir: mode === "e2e" ? "dist/e2e" : "dist/out",
    emptyOutDir: true,
    target: "node20",
    minify: false,
    sourcemap: true,
    lib: {
      entry: entries(mode),
      formats: ["cjs"],
    },
    rolldownOptions: {
      platform: "node",
      external: (id) => external.has(id),
      output: {
        entryFileNames: (chunk) => (chunk.name === "infoview" ? "infoview.js" : "[name].cjs"),
      },
    },
  },
  test: { include: ["src/**/*_test.ts", "scripts/**/*_test.ts"] },
  fmt: { ignorePatterns: ["dist/**", "abbreviations.json"] },
  lint: {
    ignorePatterns: ["dist/**"],
    options: { typeAware: true, typeCheck: true },
  },
}));
