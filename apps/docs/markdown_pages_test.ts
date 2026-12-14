import { mkdtempSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { describe, expect, it } from "vite-plus/test";
import { docsPages, layoutDocsPage } from "./layout";
import { buildSite, decodeFiles, encodeFiles, safePath, writePages } from "./markdown_pages";

describe("Markdown pages", () => {
  it("should decode the stream it encodes, escapes included", () => {
    const files = [
      ["index.md", "# Home\n"],
      ["a\\b/c.md", "NUL \0 and backslash \\0 \\\\"],
      ["empty.md", ""],
    ] as const;
    const stream = encodeFiles(files);
    expect(stream).toBe(
      "index.md\0# Home\n\0a\\\\b/c.md\0NUL \\0 and backslash \\\\0 \\\\\\\\\0empty.md\0\0",
    );
    expect(decodeFiles(stream)).toEqual(files);
    expect(decodeFiles("")).toEqual([]);
  });

  it("should reject a malformed stream", () => {
    expect(decodeFiles("path")).toBeUndefined();
    expect(decodeFiles("path\0")).toBeUndefined();
    expect(decodeFiles("pa\\th\0contents\0")).toBeUndefined();
    expect(decodeFiles("path\0contents\\")).toBeUndefined();
  });

  it("should write only below the output directory", () => {
    expect(safePath("cli/index.html")).toBe(true);
    expect(safePath("")).toBe(false);
    expect(safePath("/index.html")).toBe(false);
    expect(safePath("../index.html")).toBe(false);
    expect(safePath("cli/../../index.html")).toBe(false);
  });

  it("should build a page source with the site's frame inputs", async () => {
    const files = await buildSite([
      [
        "index.md",
        "---\ntitle: Home\ndescription: The first page.\n---\n\n# Home\n\n## Next {#next}\n\nSee [the guide](guide/index.md).\n\n```sh\nls\n```\n",
      ],
      ["guide/index.md", "# Guide\n"],
    ]);
    const page = files.find(([path]) => path === "index.html")?.[1] ?? "";
    expect(page).toContain("<title>Home — Ag2O</title>");
    expect(page).toContain('<meta name="description" content="The first page." />');
    expect(page).toContain("<h1>Home</h1>");
    expect(page).toContain('<h2 id="next">Next</h2>');
    expect(page).toContain('<a href="guide/">the guide</a>');
    expect(page).toContain('<pre><code class="language-sh">ls</code></pre>');
    expect(files.map(([path]) => path)).toContain("guide/index.html");
  });

  it("should give every documentation page a source that its frame accepts", async () => {
    const content = fileURLToPath(new URL("content", import.meta.url));
    const root = mkdtempSync(join(tmpdir(), "ag2o-docs-"));
    try {
      const written = await writePages(content, root);
      expect([...written].sort()).toEqual(docsPages.map(({ path }) => `${path}index.html`).sort());
      for (const [index, { path, title }] of docsPages.entries()) {
        const framed = layoutDocsPage(readFileSync(join(root, path, "index.html"), "utf8"), index);
        expect(framed).toContain(`<h1>${title}</h1>`);
      }
    } finally {
      rmSync(root, { recursive: true, force: true });
    }
  });
});
