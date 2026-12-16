import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { defineConfig, type Plugin } from "vite-plus";

// The infoview, built into dist/ with fixed names: ag2o embeds index.html,
// infoview.js and infoview.css in its binary, and editor hosts load the
// script and stylesheet from there. demo.html adds a host that plays the
// editor and the server, for the browser tests.
const root = fileURLToPath(new URL(".", import.meta.url));

// `import paths from "codicon:NAME"` bundles one icon of VS Code's Codicons
// (@vscode/codicons, CC BY 4.0) as its path data, with coordinates rounded
// to hundredths of the 16-unit grid: the view draws the few icons it uses
// as inline SVG, so no font or remote resource is needed.
const codicons: Plugin = {
  name: "ag2o-codicons",
  resolveId: (id) => (id.startsWith("codicon:") ? `\0${id}` : undefined),
  load(id) {
    if (!id.startsWith("\0codicon:")) return undefined;
    const name = id.slice("\0codicon:".length);
    if (!/^[a-z0-9-]+$/.test(name)) throw new Error(`bad codicon name ${name}`);
    const source = readFileSync(
      `${root}node_modules/@vscode/codicons/src/icons/${name}.svg`,
      "utf8",
    );
    const paths = [...source.matchAll(/<path([^>]*)>/g)].map(([, attributes]) => {
      const d = /\sd="([^"]+)"/.exec(attributes)?.[1] ?? "";
      const rounded = d
        .replace(
          /-?(?:\d*\.\d+|\d+)(?:e[-+]?\d+)?/gi,
          (n) => ` ${Math.round(Number(n) * 100) / 100}`,
        )
        .replace(/\s+/g, " ")
        .replace(/ ?([A-Za-z]) ?/g, "$1")
        .replace(/ -/g, "-")
        .trim();
      return attributes.includes('fill-rule="evenodd"') ? [rounded, 1] : [rounded];
    });
    return `export default ${JSON.stringify(paths)};`;
  },
};

export default defineConfig({
  root,
  base: "./",
  plugins: [codicons],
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
