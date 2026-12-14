import { readFileSync } from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { colorAgdaBlocks, colorShellBlocks } from "@ag2o/brand/code_blocks";
import { brandApp, buildCommit, checkerWorker } from "@ag2o/brand/site";
import { defineConfig } from "vite-plus";
import { docsPages, layoutDocsPage, pageIndex } from "./layout";

// The documentation, mounted at docs/. Each page is a directory with an
// index.html, listed in reading order in layout.ts.
const root = fileURLToPath(new URL(".", import.meta.url));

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

export default defineConfig({
  ...brandApp("docs/"),
  root,
  build: {
    ...brandApp("docs/").build,
    rolldownOptions: {
      input: Object.fromEntries(
        docsPages.map(({ path }) => [
          path ? path.slice(0, -1) : "index",
          join(root, path, "index.html"),
        ]),
      ),
    },
  },
  test: { include: ["*_test.ts"] },
  lint: { options: { typeAware: true, typeCheck: true } },
  plugins: [
    {
      name: "ag2o-documentation",
      transformIndexHtml: {
        order: "pre",
        handler(html, { filename }) {
          // Each page gets its frame, its results, and its coloured code.
          const page = pageIndex(filename.slice(root.length).split("\\").join("/"));
          const framed = page < 0 ? html : layoutDocsPage(html, page);
          return colorAgdaBlocks(colorShellBlocks(renderProgress(framed)), checkerWorker);
        },
      },
    },
  ],
});
