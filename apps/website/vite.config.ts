import { execFileSync } from "node:child_process";
import { cpSync, mkdirSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { defineConfig } from "vite-plus";
import { colorAgdaBlocks } from "./docs/code_blocks";

const generated = new URL("../../_build/default/apps/website/playground/", import.meta.url);
const opam =
  process.env.OPAM_SWITCH_PREFIX ?? fileURLToPath(new URL("../../_opam/", import.meta.url));

// The commit shown in the colophon: GitHub Actions names it, and a local build
// asks Git. A build outside a checkout shows none.
function buildCommit() {
  if (process.env.GITHUB_SHA) return process.env.GITHUB_SHA;
  try {
    return execFileSync("git", ["rev-parse", "HEAD"], { encoding: "utf8" }).trim();
  } catch {
    return "";
  }
}

// Keep both the current results and the release comparison readable without JavaScript.
function renderProgress(html: string) {
  if (!html.includes("<!-- package-results -->")) return html;
  const readme = readFileSync(new URL("../../README.md", import.meta.url), "utf8").replaceAll(
    "\r\n",
    "\n",
  );
  const table = readme.split("| Package | Checked | Coverage |")[1]?.trim().split("\n\n")[0];
  if (!table) throw new Error("Missing package coverage table in README.md");
  const rows = table.split("\n").slice(1);
  if (!rows.length) throw new Error("No package results in README.md");
  const revision = buildCommit();
  const ref = /^[0-9a-f]{40}$/.test(revision) ? revision : "main";
  const reports = `https://github.com/ubugeeei-prod/agda-oxide/blob/${ref}`;
  const results = rows
    .map((row) => {
      const cells =
        /^\| \[([\w .`-]+)\]\((\.x\/bench\/history\/[\w./#-]+)\) \| (≥?[\d,]+ \/ [\d,]+) \| ([\d.]+%) \|$/.exec(
          row,
        );
      if (!cells) throw new Error(`Unexpected package result in README.md: ${row}`);
      const [, name, report, checked, coverage] = cells;
      return `<tr><th scope="row"><a href="${reports}/${report}">${name.replaceAll("`", "")}</a></th><td>${checked}</td><td>${coverage}</td></tr>`;
    })
    .join("\n");
  const release = /\[Cubical v0\.9\]\([^)]+\) passed \*\*([\d,]+ \/ [\d,]+ \([\d.]+%\))\*\*/.exec(
    readme,
  );
  if (!release) throw new Error("Missing Cubical v0.9 comparison in README.md");
  return html
    .replace("<!-- package-results -->", results)
    .replace("<!-- cubical-release -->", release[1]);
}

// The design handoff ships its fonts with their licenses, and records the
// sources of its images.
const design = new URL("./public/design/agda-oxide/", import.meta.url);
const designNotices = [
  ["assets/fonts/Archivo-OFL.txt", "archivo.txt"],
  ["assets/fonts/EBGaramond-OFL.txt", "eb_garamond.txt"],
  ["assets/fonts/IBMPlexMono-OFL.txt", "ibm_plex_mono.txt"],
  ["assets/fonts/JuliaMono-OFL.txt", "juliamono.txt"],
  ["ASSET-SOURCES.md", "asset_sources.md"],
] as const;

// The landing page is the site root with documentation and a playground in their own
// directories. The checker worker lives with the playground.
const pages = {
  landing: fileURLToPath(new URL("index.html", import.meta.url)),
  docs: fileURLToPath(new URL("docs/index.html", import.meta.url)),
  tutorial: fileURLToPath(new URL("tutorial/index.html", import.meta.url)),
  playground: fileURLToPath(new URL("playground/index.html", import.meta.url)),
  // A counter written in Agda and compiled by ag2o build --target js.
  agdaDemo: fileURLToPath(new URL("agda_demo/index.html", import.meta.url)),
};

export default defineConfig({
  base: "./",
  build: { rolldownOptions: { input: pages } },
  define: { "import.meta.env.AGX_COMMIT": JSON.stringify(buildCommit()) },
  test: { include: ["playground/src/**/*_test.ts"] },
  fmt: {
    // The design handoff stays byte-identical to the owner's files, and so
    // does ag2o's output in agda_demo/generated/, which Dune compares.
    ignorePatterns: [
      "dist/**",
      "playwright-report/**",
      "test-results/**",
      "public/design/**",
      "agda_demo/generated/**",
    ],
  },
  lint: {
    ignorePatterns: ["agda_demo/generated/**"],
    options: { typeAware: true, typeCheck: true },
  },
  plugins: [
    {
      name: "ag2o-documentation",
      transformIndexHtml: {
        order: "pre",
        handler(html) {
          // Agda code blocks are colored by the checker the playground runs.
          return colorAgdaBlocks(
            renderProgress(html),
            fileURLToPath(new URL("agx_worker.bc.wasm.js", generated)),
          );
        },
      },
    },
    {
      name: "agx-wasm-artifacts",
      apply: "build",
      writeBundle({ dir }) {
        if (!dir) throw new Error("The website build requires an output directory");
        for (const asset of ["agx_worker.bc.wasm.js", "agx_worker.bc.wasm.assets"]) {
          cpSync(new URL(asset, generated), join(dir, "playground", "backend", asset), {
            recursive: true,
          });
        }
        const licenses = join(dir, "licenses");
        mkdirSync(licenses, { recursive: true });
        cpSync(new URL("../../LICENSE", import.meta.url), join(licenses, "agx.txt"));
        cpSync(
          new URL("./node_modules/monaco-editor/LICENSE", import.meta.url),
          join(licenses, "monaco.txt"),
        );
        cpSync(
          new URL("./node_modules/monaco-editor/ThirdPartyNotices.txt", import.meta.url),
          join(licenses, "monaco_third_party.txt"),
        );
        for (const [source, notice] of designNotices) {
          cpSync(new URL(source, design), join(licenses, notice));
        }
        cpSync(
          join(opam, "doc", "wasm_of_ocaml-compiler", "LICENSE"),
          join(licenses, "wasm_of_ocaml.txt"),
        );
      },
    },
  ],
});
