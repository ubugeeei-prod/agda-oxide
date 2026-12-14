import { mkdtempSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { writePages } from "@ag2o/docs/markdown_pages";
import { describe, expect, it } from "vite-plus/test";
import { layoutLandingPage } from "./landing";

describe("landing page", () => {
  it("should frame the heading, the tagline and the links of its source", () => {
    const page = layoutLandingPage(`<title>x — Ag2O</title>
<meta name="description" content="About &quot;x&quot;." />
<article>
<h1>x</h1>
<p>A line,<br />another.</p>
<p><a class="read-link" href="docs/">Read</a></p>
</article>`);
    expect(page).toContain("<title>Ag2O — x</title>");
    expect(page).toContain('<meta property="og:description" content="About &quot;x&quot;." />');
    expect(page).toContain('<h1 class="title">x</h1>');
    expect(page).toContain(
      '<div class="introduction">\n<p>A line,<br />another.</p>\n<a class="read-link" href="docs/">Read</a>\n</div>',
    );
  });

  it("should reject a source without its paragraph of links", () => {
    expect(() =>
      layoutLandingPage('<meta name="description" content="" /><article><h1>x</h1></article>'),
    ).toThrow("a paragraph of links");
  });

  it("should frame the page built from content/index.md", async () => {
    const root = mkdtempSync(join(tmpdir(), "ag2o-landing-"));
    try {
      await writePages(fileURLToPath(new URL("content", import.meta.url)), root);
      const page = layoutLandingPage(readFileSync(join(root, "index.html"), "utf8"));
      expect(page).toContain("<title>Ag2O — agda-oxide</title>");
      expect(page).toContain('<a class="read-link" href="docs/progress/#packages">');
    } finally {
      rmSync(root, { recursive: true, force: true });
    }
  });
});
