import { describe, expect, it } from "vite-plus/test";
import { docsPages, layoutDocsPage, legacyTarget, pageIndex, sectionHeadings } from "./layout";

const source = (title: string, body: string) => `<!doctype html>
<html lang="en">
  <head>
    <title>${title} — Ag2O</title>
    <meta
      name="description"
      content="About ${title}."
    />
  </head>
  <body>
    <article>
      ${body}
    </article>
  </body>
</html>`;

describe("documentation layout", () => {
  it("should list each page once in a directory of its own", () => {
    const paths = docsPages.map(({ path }) => path);
    expect(new Set(paths).size).toBe(paths.length);
    expect(paths[0]).toBe("");
    for (const path of paths.slice(1)) expect(path).toMatch(/^[a-z_]+\/$/);
  });

  it("should find a page from its source path", () => {
    expect(pageIndex("index.html")).toBe(0);
    expect(pageIndex("cli/index.html")).toBe(1);
    expect(pageIndex("missing/index.html")).toBe(-1);
  });

  it("should send every anchor of the single-page documentation to its page", () => {
    expect(legacyTarget("#start")).toBeUndefined();
    expect(legacyTarget("#cli")).toBe("cli/");
    expect(legacyTarget("#tools")).toBe("compiler/");
    expect(legacyTarget("#progress")).toBe("progress/");
    expect(legacyTarget("#agentic-trunk-based-development")).toBe("development/");
    expect(legacyTarget("#community")).toBe("community/");
    expect(legacyTarget("#unknown")).toBeUndefined();
  });

  it("should read the section headings for On this page", () => {
    expect(
      sectionHeadings('<h1>T</h1><h2 id="a">First <code>x</code></h2><h2 id="b-c">Second</h2>'),
    ).toEqual([
      { id: "a", text: "First x" },
      { id: "b-c", text: "Second" },
    ]);
  });

  it("should frame a middle page with its contents, margin and neighbours", () => {
    const html = layoutDocsPage(
      source("Compiler and proofs", '<h1>Compiler and proofs</h1>\n<h2 id="run">Run</h2>'),
      2,
    );
    expect(html).toContain('<link rel="canonical" href="https://ag2o.dev/docs/compiler/" />');
    expect(html).toContain('<meta property="og:title" content="Compiler and proofs — Ag2O" />');
    expect(html).toContain('<a href="../compiler/" aria-current="page">Compiler and proofs</a>');
    expect(html).toContain('<a href="../">Getting started</a>');
    expect(html).toContain('<a class="folio-wordmark" href="../../"');
    expect(html).toContain('<p class="folio">3 of 6</p>');
    expect(html).toMatch(/<\/h1>\n<nav class="on-this-page"[\s\S]*<a href="#run">Run<\/a>/);
    expect(html).toContain(
      '<a class="pager-previous" href="../cli/" rel="prev"><span class="pager-label">Previous</span> <span class="pager-title">Run ag2o locally</span></a>',
    );
    expect(html).toContain(
      '<a class="pager-next" href="../progress/" rel="next"><span class="pager-label">Next</span> <span class="pager-title">Development progress</span></a>',
    );
    expect(html).not.toContain("location.replace");
  });

  it("should give the first page no previous link and the redirects", () => {
    const html = layoutDocsPage(source("Documentation", "<h1>Getting started</h1>"), 0);
    expect(html).not.toContain('rel="prev"');
    expect(html).toContain('<a class="pager-next" href="cli/" rel="next">');
    expect(html).toContain('<a href="./" aria-current="page">Getting started</a>');
    expect(html).toContain('"tools":"compiler/"');
    expect(html).not.toContain('class="on-this-page"');
  });

  it("should give the last page no next link", () => {
    const last = docsPages.length - 1;
    const html = layoutDocsPage(source("Community", "<h1>Community</h1>"), last);
    expect(html).not.toContain('rel="next"');
    expect(html).toContain('<a class="pager-previous" href="../development/" rel="prev">');
  });

  it("should reject a page without its title first", () => {
    expect(() => layoutDocsPage(source("Bad", "<p>No title</p>"), 1)).toThrow("<h1>");
  });
});
