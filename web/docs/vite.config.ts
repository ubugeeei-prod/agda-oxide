import { readFileSync } from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { colorAgdaBlocks, colorShellBlocks } from "@ag2o/brand/code_blocks";
import { brandApp, buildCommit, checkerWorker } from "@ag2o/brand/site";
import { defineConfig } from "vite-plus";
import { docsPages, layoutDocsPage, pageIndex } from "./layout";
import { writePages } from "./markdown_pages";

// The documentation, mounted at docs/. Each page is written in Markdown in
// content/<path>index.md and listed in reading order in layout.ts. The build
// first writes its source to <path>index.html with ag2o-docs_site.
const root = fileURLToPath(new URL(".", import.meta.url));
const content = join(root, "content");

// Keep both the current results and the release comparison readable without JavaScript.
function renderProgress(html: string) {
  const packages = /<tbody id="package-results"><\/tbody>/;
  if (!packages.test(html)) return html;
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
        /^\| (&emsp;↳ )?\[([\w .`-]+)\]\((\.x\/bench\/history\/[\w./#-]+)\) \| (≥?[\d,]+ \/ [\d,]+) \| ([\d.]+%) \|$/.exec(
          row,
        );
      if (!cells) throw new Error(`Unexpected package result in README.md: ${row}`);
      const [, prefix = "", name, report, checked, coverage] = cells;
      return `<tr><th scope="row">${prefix}<a href="${reports}/${report}">${name.replaceAll("`", "")}</a></th><td>${checked}</td><td>${coverage}</td></tr>`;
    })
    .join("\n");
  const release = /\[Cubical v0\.9\]\([^)]+\) stops at ([\d,]+) \/ ([\d,]+)/.exec(readme);
  if (!release) throw new Error("Missing Cubical v0.9 comparison in README.md");
  const [, passed, total] = release;
  const percent = (100 * Number(passed.replaceAll(",", ""))) / Number(total.replaceAll(",", ""));
  if (!(percent >= 0 && percent <= 100)) throw new Error("Invalid Cubical v0.9 coverage");
  const comparison = `${passed} / ${total} (${percent.toFixed(2)}%)`;
  return html
    .replace(packages, `<tbody>\n${results}\n</tbody>`)
    .replace(`<strong id="cubical-release"></strong>`, `<strong>${comparison}</strong>`);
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
  // The page sources and the generator are built, not written by hand.
  fmt: { ignorePatterns: ["generated/**", "index.html", "*/index.html"] },
  lint: {
    ignorePatterns: ["generated/**"],
    options: { typeAware: true, typeCheck: true },
  },
  plugins: [
    {
      name: "ag2o-documentation-sources",
      async buildStart() {
        await writePages(content, root);
      },
      configureServer(server) {
        // Rebuild the page sources when their Markdown changes.
        server.watcher.add(content);
        server.watcher.on("all", (_, file) => {
          if (!file.startsWith(content)) return;
          void writePages(content, root).then(
            () => server.ws.send({ type: "full-reload" }),
            (error: unknown) => server.config.logger.error(String(error)),
          );
        });
      },
    },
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
